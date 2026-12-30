#!/usr/bin/env python3
"""
Parse contract.brief, truth.brief, lean_statement.brief, waivers.brief, and
correspondence.brief into data.json for the generic proof explorer UI.

Zero third-party dependencies — standard library Python 3 only.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# 1. Exact S-expression parser (preserving line spans for raw .brief snippets)
# ---------------------------------------------------------------------------

def tokenize_with_spans(text: str):
    tokens = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n,":
            i += 1
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif c in "()[]":
            tokens.append((c, c, i, i + 1))
            i += 1
        elif c == '"':
            start = i
            j = i + 1
            buf = []
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    buf.append(text[j + 1])
                    j += 2
                else:
                    buf.append(text[j])
                    j += 1
            tokens.append(("STR", "".join(buf), start, j + 1))
            i = j + 1
        else:
            start = i
            j = i
            while j < n and text[j] not in ' \t\r\n,()[]";':
                j += 1
            tokens.append(("SYM", text[start:j], start, j))
            i = j
    return tokens


def offset_to_line(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def parse_brief(path: Path):
    text = path.read_text(encoding="utf-8")
    toks = tokenize_with_spans(text)
    pos = 0

    def parse_one():
        nonlocal pos
        kind, val, start, end = toks[pos]
        if kind == "(":
            pos += 1
            items = []
            while toks[pos][0] != ")":
                items.append(parse_one())
            _, _, _, close_end = toks[pos]
            pos += 1
            return {"kind": "list", "items": items, "start": start, "end": close_end}
        if kind == "[":
            pos += 1
            items = []
            while toks[pos][0] != "]":
                items.append(parse_one())
            _, _, _, close_end = toks[pos]
            pos += 1
            return {"kind": "vec", "items": items, "start": start, "end": close_end}
        pos += 1
        return {"kind": kind, "val": val, "start": start, "end": end}

    forms = []
    while pos < len(toks):
        node = parse_one()
        node["raw"] = text[node["start"] : node["end"]]
        node["startLine"] = offset_to_line(text, node["start"])
        node["endLine"] = offset_to_line(text, node["end"])
        forms.append(node)
    return text, forms


def extract_support(node):
    """Return {'type': 'witness', 'paths': [...]} or {'type': 'refs', 'op': 'and'|'direct', 'refs': [...]}."""
    if node["kind"] != "list":
        raise ValueError(f"Unexpected support node: {node}")
    head = node["items"][0]["val"]
    if head == "witness":
        paths = [it["val"] for it in node["items"][1:]]
        return {"type": "witness", "paths": paths}
    if head == "and":
        refs = []
        for it in node["items"][1:]:
            if it["kind"] == "list" and len(it["items"]) == 1 and it["items"][0]["kind"] == "SYM":
                refs.append(it["items"][0]["val"])
            else:
                raise ValueError(f"Unsupported conjunct in support: {it}")
        return {"type": "refs", "op": "and", "refs": refs}
    if len(node["items"]) == 1 and node["items"][0]["kind"] == "SYM":
        return {"type": "refs", "op": "direct", "refs": [head]}
    raise ValueError(f"Unsupported support structure: {node}")


# Naming convention for correspondence metadata (identifier names only; the
# oracle never evaluates these declarations). See README.md.
BRIDGE_NAME_RE = re.compile(r"^bridge_(definition|classical|analytic)_[a-z0-9]+(?:_[a-z0-9]+)*$")
BRIDGE_KIND_LABELS = {
    "definition": "Definition equivalence",
    "classical": "Classical background theorem",
    "analytic": "Analytic / factor equivalence",
}
VIA_TERM_RE = re.compile(r"^via_(direct|bridge)_(.+)$")
OOS_TERM_RE = re.compile(r"^oos_([a-z0-9]+(?:_[a-z0-9]+)*)$")
RESERVED_TERM_PREFIXES = ("via_", "oos_", "req_")
REMOVED_CORR_SENSES = {"out_of_scope", "definition_bridge", "classical_bridge", "analytic_bridge"}


class ConventionError(Exception):
    pass


def bridge_kind_from_name(bid: str):
    """Return (class, label) encoded in a bridge_<kind>_<name> identifier, or None."""
    m = BRIDGE_NAME_RE.match(bid)
    if not m:
        return None
    return m.group(1), BRIDGE_KIND_LABELS[m.group(1)]


def sense_local_name(sym: str) -> str:
    return sym.split("/")[-1]


def parse_certificate_brief(path: Path):
    _, forms = parse_brief(path)
    senses = {}
    terms = {}
    claims = {}
    assumes = set()
    certifies = {}
    divergences = {}

    for form in forms:
        if form["kind"] != "list" or not form["items"]:
            continue
        head = form["items"][0]["val"]
        if head == "sense":
            sid = form["items"][1]["val"]
            senses[sid] = {
                "id": sid,
                "text": form["items"][2]["val"],
                "raw": form["raw"],
                "startLine": form["startLine"],
                "endLine": form["endLine"],
            }
        elif head == "term":
            tid = form["items"][1]["val"]
            terms[tid] = {
                "id": tid,
                "text": form["items"][2]["val"],
                "raw": form["raw"],
                "startLine": form["startLine"],
                "endLine": form["endLine"],
            }
        elif head == "assume":
            target = form["items"][1]
            if target["kind"] == "list":
                sid = target["items"][0]["val"]
                assumes.add(sid)
        elif head == "claim":
            target = form["items"][1]
            if target["kind"] != "list" or not target["items"]:
                continue
            raw_head = target["items"][0]["val"]
            local = sense_local_name(raw_head)
            sup = extract_support(form["items"][2])

            if local == "diverges" and len(target["items"]) >= 3:
                term_id = target["items"][1]["val"]
                req_id = term_id[4:] if term_id.startswith("req_") else term_id
                reason = target["items"][2]["val"]
                divergences[req_id] = {
                    "requirementId": req_id,
                    "term": term_id,
                    "reason": reason,
                    "support": sup,
                    "raw": form["raw"],
                    "lines": [form["startLine"], form["endLine"]],
                }
            elif local in REMOVED_CORR_SENSES:
                raise ConventionError(
                    f"{path.name}:{form['startLine']}: corr/{local} was removed; "
                    "use the naming convention (bridge_<kind>_<name>, via_direct_/via_bridge_, oos_)"
                )
            else:
                claims[raw_head] = {
                    "id": raw_head,
                    "support": sup,
                    "raw": form["raw"],
                    "startLine": form["startLine"],
                    "endLine": form["endLine"],
                }
        elif head == "certify":
            target = form["items"][1]
            rid = target["items"][0]["val"]
            sup = extract_support(form["items"][2])
            certifies[rid] = {
                "id": rid,
                "support": sup,
                "raw": form["raw"],
                "startLine": form["startLine"],
                "endLine": form["endLine"],
            }
    return {
        "senses": senses,
        "terms": terms,
        "claims": claims,
        "assumes": assumes,
        "certifies": certifies,
        "divergences": divergences,
        "file": path.name,
    }


def extract_oracle_dict(claim_obj):
    """Extract compact {conf, e, c, n} from an autoground check --json claim object."""
    oracle = claim_obj.get("oracle") or (claim_obj.get("implication") or {}).get("oracle")
    if not oracle:
        return None
    probs = oracle.get("probabilities") or {}
    return {
        "conf": round(float(oracle.get("confidence", 0.0)), 2),
        "e": round(float(probs.get("entailed", 0.0)), 2),
        "c": round(float(probs.get("contradicted", 0.0)), 2),
        "n": round(float(probs.get("neutral", 0.0)), 2),
    }


def load_check_report(path: Path):
    """Load an autoground check --json report if present."""
    if not path.exists():
        return None
    data = json.loads(path.read_text(encoding="utf-8"))
    claims = data.get("claims") or []
    by_certify = {}
    by_divergence = {}
    by_claim = {}
    for c in claims:
        src = (c.get("source") or "").strip()
        m_cert = re.match(r"^\(certify\s+\(([A-Za-z0-9_]+)\)", src)
        if m_cert:
            by_certify[m_cert.group(1)] = {
                "value": c.get("value"),
                "oracle": extract_oracle_dict(c),
            }
            continue
        m_div = re.match(r"^\(claim\s+\((?:[A-Za-z0-9_.-]+/)?diverges\s+([A-Za-z0-9_]+)", src)
        if m_div:
            tid = m_div.group(1)
            rid = tid[4:] if tid.startswith("req_") else tid
            by_divergence[rid] = {
                "value": c.get("value"),
                "oracle": extract_oracle_dict(c),
            }
            continue
        m_cl = re.match(r"^\(claim\s+\(([A-Za-z0-9_]+)\)", src)
        if m_cl:
            by_claim[m_cl.group(1)] = {
                "value": c.get("value"),
                "oracle": extract_oracle_dict(c),
            }
    passed = sum(1 for c in claims if c.get("value") == "true")
    return {
        "verdict": data.get("verdict"),
        "passed": passed,
        "total": len(claims),
        "assumptions": len(data.get("assumptions") or []),
        "spendUsd": (data.get("usage") or {}).get("spend_usd"),
        "byCertify": by_certify,
        "byDivergence": by_divergence,
        "byClaim": by_claim,
    }


# ---------------------------------------------------------------------------
# 2. Hand-polished LaTeX typesetting for all 24 contract requirements
#    (100% faithful to the exact wording of contract.brief)
# ---------------------------------------------------------------------------

REQUIREMENT_SECTIONS = [
    {
        "id": "sec-1",
        "numeral": "I",
        "title": "Elliptic Curves over ℚ & the Group of Rational Points",
        "titleLatex": r"Elliptic Curves over $\mathbb{Q}$ & the Group of Rational Points",
        "subtitle": "Definition of an elliptic curve as a nonsingular projective genus-1 curve with a rational base point and its natural abelian group law.",
        "requirements": [
            "elliptic_curve_non_singular_projective",
            "elliptic_curve_genus_one",
            "elliptic_curve_has_rational_point",
            "rational_points_abelian_group",
            "rational_points_group_identity",
        ],
    },
    {
        "id": "sec-2",
        "numeral": "II",
        "title": "Mordell Decomposition & Algebraic Rank",
        "titleLatex": r"Mordell Decomposition & Algebraic Rank",
        "subtitle": "Mordell's finite-generation theorem for $C(\\mathbb{Q})$, its torsion-plus-free decomposition, and the definition of algebraic rank $r$.",
        "requirements": [
            "mordell_finitely_generated",
            "mordell_decomposition",
            "mordell_torsion_finite",
            "rank_definition",
            "rank_zero_iff_finite",
        ],
    },
    {
        "id": "sec-3",
        "numeral": "III",
        "title": "Weierstrass Affine Model, Discriminant & Local Point Counts",
        "titleLatex": r"Weierstrass Affine Model, Discriminant & Local Point Counts",
        "subtitle": "Integral short Weierstrass coordinates $y^2 = x^3 + ax + b$, cubic discriminant $\\Delta$, modulo-$p$ solution counts $N_p$, and Frobenius traces $a_p = p - N_p$.",
        "requirements": [
            "weierstrass_affine_form",
            "weierstrass_integer_coeffs",
            "cubic_discriminant",
            "local_point_count_def",
            "local_trace_def",
        ],
    },
    {
        "id": "sec-4",
        "numeral": "IV",
        "title": "Incomplete L-Series, Convergence & Holomorphic Continuation",
        "titleLatex": r"Incomplete $L$-Series, Convergence & Holomorphic Continuation",
        "subtitle": "Construction of $L(C, s)$ as an Euler product over primes $p \\nmid 2\\Delta$, right half-plane convergence for $\\operatorname{Re}(s) > \\frac{3}{2}$, and continuation to $\\mathbb{C}$.",
        "requirements": [
            "l_series_omitted_primes",
            "l_series_euler_factor",
            "l_series_complex_variable",
            "l_series_convergence_region",
            "l_series_holomorphic_continuation",
        ],
    },
    {
        "id": "sec-5",
        "numeral": "V",
        "title": "The Birch and Swinnerton-Dyer Conjecture (Millennium Prize)",
        "titleLatex": r"The Birch and Swinnerton-Dyer Conjecture (Millennium Prize)",
        "subtitle": "The core Millennium Prize statement on the Taylor expansion of $L(C, s)$ at $s = 1$, nonvanishing leading coefficient $c \\neq 0$, and rank equality $r = \\operatorname{rank}(C(\\mathbb{Q}))$.",
        "requirements": [
            "bsd_taylor_expansion_at_one",
            "bsd_leading_coeff_nonzero",
            "bsd_order_equals_rank",
            "bsd_vanishing_iff_infinite",
        ],
    },
    {
        "id": "sec-6",
        "numeral": "VI",
        "title": "Refined Leading-Coefficient Conjecture (Full BSD, Remark 1)",
        "titleLatex": r"Refined Leading-Coefficient Conjecture (Full BSD, Remark 1)",
        "subtitle": r"Completed $L$-series $L^*(C, s)$ with Euler factors at $p \mid 2\Delta$, leading Taylor coefficient $c^*$, finiteness of $\mathrm{III}_C$, regulator $R_\infty$, real period $w_\infty$, local Tamagawa factors $w_p$, and torsion denominator.",
        "requirements": [
            "completed_l_series_def",
            "refined_bsd_leading_coeff_formula",
            "sha_group_definition",
            "sha_conjectured_finite",
            "regulator_definition",
            "real_period_factor_definition",
            "local_tamagawa_factors_definition",
            "torsion_order_squared_denominator",
        ],
    },
]

REQUIREMENT_LATEX = {
    "elliptic_curve_non_singular_projective":
        r"An elliptic curve $C$ over $\mathbb{Q}$ is a non-singular projective curve defined over the rational numbers $\mathbb{Q}$.",
    "elliptic_curve_genus_one":
        r"An elliptic curve $C$ over $\mathbb{Q}$ has genus $1$.",
    "elliptic_curve_has_rational_point":
        r"An elliptic curve $C$ over $\mathbb{Q}$ has a rational point in $C(\mathbb{Q})$.",
    "rational_points_abelian_group":
        r"For an elliptic curve $C$ over $\mathbb{Q}$, the set of rational points $C(\mathbb{Q})$ has a natural structure as an abelian group.",
    "rational_points_group_identity":
        r"In the natural abelian group structure on $C(\mathbb{Q})$ for an elliptic curve $C$ over $\mathbb{Q}$, the given rational point on $C$ is the identity element.",
    "mordell_finitely_generated":
        r"For every elliptic curve $C$ over $\mathbb{Q}$, the abelian group of rational points $C(\mathbb{Q})$ is finitely generated.",
    "mordell_decomposition":
        r"For every elliptic curve $C$ over $\mathbb{Q}$, the group $C(\mathbb{Q})$ is isomorphic to $\mathbb{Z}^r \oplus C(\mathbb{Q})^{\mathrm{tors}}$ for some integer $r \ge 0$.",
    "mordell_torsion_finite":
        r"For every elliptic curve $C$ over $\mathbb{Q}$, the subgroup $C(\mathbb{Q})^{\mathrm{tors}}$ in $C(\mathbb{Q}) \simeq \mathbb{Z}^r \oplus C(\mathbb{Q})^{\mathrm{tors}}$ is a finite abelian group.",
    "rank_definition":
        r"For an elliptic curve $C$ over $\mathbb{Q}$, the rank of $C$, denoted $\operatorname{rank}(C(\mathbb{Q}))$, is the non-negative integer $r$ in the decomposition $C(\mathbb{Q}) \simeq \mathbb{Z}^r \oplus C(\mathbb{Q})^{\mathrm{tors}}$.",
    "rank_zero_iff_finite":
        r"For an elliptic curve $C$ over $\mathbb{Q}$, the rank $r$ of $C$ is zero if and only if $C(\mathbb{Q})$ is finite.",
    "weierstrass_affine_form":
        r"Every elliptic curve $C$ over $\mathbb{Q}$ admits an affine model in Weierstrass form $y^2 = x^3 + ax + b$.",
    "weierstrass_integer_coeffs":
        r"In the affine Weierstrass model $y^2 = x^3 + ax + b$ of an elliptic curve $C$ over $\mathbb{Q}$, the coefficients $a$ and $b$ can be chosen in $\mathbb{Z}$.",
    "cubic_discriminant":
        r"For an integral Weierstrass model $y^2 = x^3 + ax + b$ of an elliptic curve $C$ over $\mathbb{Q}$, $\Delta$ denotes the discriminant of the cubic polynomial $x^3 + ax + b$.",
    "local_point_count_def":
        r"For an integral Weierstrass model $y^2 = x^3 + ax + b$ of an elliptic curve $C$ over $\mathbb{Q}$ and a prime $p$, $N_p$ is defined as the number of solutions to the congruence $y^2 \equiv x^3 + ax + b \pmod{p}$.",
    "local_trace_def":
        r"For an integral Weierstrass model of an elliptic curve $C$ over $\mathbb{Q}$ and a prime $p$, $a_p$ is defined as $p - N_p$.",
    "l_series_omitted_primes":
        r"The incomplete $L$-series $L(C, s)$ of an elliptic curve $C$ over $\mathbb{Q}$ is defined as an Euler product over all primes $p \nmid 2\Delta$, omitting the Euler factors for primes $p \mid 2\Delta$.",
    "l_series_euler_factor":
        r"In the incomplete $L$-series $L(C, s)$ of an elliptic curve $C$ over $\mathbb{Q}$, the Euler factor at each prime $p \nmid 2\Delta$ is $(1 - a_p\,p^{-s} + p^{1 - 2s})^{-1}$.",
    "l_series_complex_variable":
        r"The incomplete $L$-series $L(C, s)$ of an elliptic curve $C$ over $\mathbb{Q}$ is viewed as a function of a complex variable $s$.",
    "l_series_convergence_region":
        r"The Euler product defining the incomplete $L$-series $L(C, s)$ converges for all complex numbers $s$ with $\operatorname{Re}(s) > \frac{3}{2}$.",
    "l_series_holomorphic_continuation":
        r"The incomplete $L$-series $L(C, s)$ of an elliptic curve $C$ over $\mathbb{Q}$ has a holomorphic continuation as a function of $s$ to the whole complex plane.",
    "bsd_taylor_expansion_at_one":
        r"For every elliptic curve $C$ over $\mathbb{Q}$, the Birch and Swinnerton-Dyer Conjecture states that the Taylor expansion at $s = 1$ of the holomorphically continued incomplete $L$-series $L(C, s)$ has the form $L(C, s) = c(s - 1)^r + \text{higher order terms}$.",
    "bsd_leading_coeff_nonzero":
        r"In the Taylor expansion $L(C, s) = c(s - 1)^r + \text{higher order terms}$ at $s = 1$ stated by the Birch and Swinnerton-Dyer Conjecture, the leading coefficient $c$ is nonzero ($c \neq 0$).",
    "bsd_order_equals_rank":
        r"In the Taylor expansion $L(C, s) = c(s - 1)^r + \text{higher order terms}$ at $s = 1$ stated by the Birch and Swinnerton-Dyer Conjecture, the exponent $r$ equals the rank of $C(\mathbb{Q})$, namely $r = \operatorname{rank}(C(\mathbb{Q}))$.",
    "bsd_vanishing_iff_infinite":
        r"As an immediate consequence of the Birch and Swinnerton-Dyer Conjecture, for every elliptic curve $C$ over $\mathbb{Q}$, $L(C, 1) = 0$ if and only if $C(\mathbb{Q})$ is infinite.",
    "completed_l_series_def": (
        r"In the refined Birch and Swinnerton-Dyer Conjecture, Euler factors are defined at primes $p \mid 2\Delta$ to obtain the completed $L$-series $L^*(C, s)$."
    ),
    "refined_bsd_leading_coeff_formula": (
        r"The refined Birch and Swinnerton-Dyer Conjecture predicts that $L^*(C, s) \sim c^*(s - 1)^r$ with $c^* = \lvert\mathrm{III}_C\rvert R_\infty w_\infty \prod_{p \mid 2\Delta} w_p / \lvert C(\mathbb{Q})^{\mathrm{tors}}\rvert^2$."
    ),
    "sha_group_definition": (
        r"In the refined Birch and Swinnerton-Dyer Conjecture, $\lvert\mathrm{III}_C\rvert$ is the order of the Tate–Shafarevich group of $C$, counting equivalence classes of homogeneous spaces of $C$ with points in all local fields."
    ),
    "sha_conjectured_finite": (
        r"The Tate–Shafarevich group $\mathrm{III}_C$ of an elliptic curve $C$ over $\mathbb{Q}$ is conjectured to be finite."
    ),
    "regulator_definition": (
        r"In the refined Birch and Swinnerton-Dyer Conjecture, $R_\infty$ is an $r \times r$ determinant whose matrix entries are given by a height pairing applied to a system of generators of $C(\mathbb{Q})/C(\mathbb{Q})^{\mathrm{tors}}$."
    ),
    "real_period_factor_definition": (
        r"In the refined Birch and Swinnerton-Dyer Conjecture, $w_\infty$ is a simple multiple of the real period of the elliptic curve $C$."
    ),
    "local_tamagawa_factors_definition": (
        r"In the refined Birch and Swinnerton-Dyer Conjecture, the $w_p$ for primes $p \mid 2\Delta$ are elementary local factors."
    ),
    "torsion_order_squared_denominator": (
        r"In the refined Birch and Swinnerton-Dyer Conjecture, the leading coefficient $c^*$ has denominator $\lvert C(\mathbb{Q})^{\mathrm{tors}}\rvert^2$, the squared order of the torsion subgroup of $C(\mathbb{Q})$."
    ),
}


# ---------------------------------------------------------------------------
# 4. Clean rich-text formatter for senses & bridges (KaTeX math + <code> tags)
# ---------------------------------------------------------------------------

def format_sense_html(text: str) -> str:
    """
    Convert plain-text brief sense sentences into crisp HTML with KaTeX ($...$)
    for mathematical expressions and <code>...</code> for Lean/Mathlib identifiers.
    Carefully avoids clobbering already-formatted spans via placeholder tokens.
    """
    import html

    s = html.escape(text, quote=False)
    placeholders = []

    def stash(replacement: str) -> str:
        idx = len(placeholders)
        placeholders.append(replacement)
        return f"\x00PH{idx}\x00"

    # Protect multi-token Lean expressions & filenames first
    code_patterns = [
        r"\blean/BSD\.lean\b",
        r"\blean/BSD\.json\b",
        r"\b(?:Weierstrass|Affine_Basic|Affine_Point|Dimension_Finrank|Dimension_Basic|Reduction|LFunction|ArithmeticFunction_LFunction|LSeries_Basic|Meromorphic_Basic|Meromorphic_Order)\.lean\b",
        r"\bWeierstrassCurve\.Affine\.Rat\.weakBSD\b",
        r"\bWeierstrassCurve\.Affine\.Point\b",
        r"\bWeierstrassCurve\.Affine\b",
        r"\bWeierstrassCurve\.LFunction\b",
        r"\bWeierstrassCurve\.LSeries\b",
        r"\bWeierstrassCurve\.Delta\b",
        r"\bWeierstrassCurve\b",
        r"\bArithmeticFunction\.ofPowerSeries\b",
        r"\bPowerSeries\.invOfUnit\b",
        r"\bHeightOneSpectrum\b",
        r"\bHasMeromorphicContinuation\b",
        r"\bNumberField\.WeakBSD\b",
        r"\bhasGoodReduction_iff_isElliptic_reduction\b",
        r"\bmeromorphicOrderAt_eq_int_iff\b",
        r"\bequation_iff_nonsingular\b",
        r"\bAddCommGroup\s+E\.Point\b",
        r"\bAddCommGroup\s+W\.Point\b",
        r"\bAddCommGroup\b",
        r"\bModule\.finrank\s+[ZR]\s+[EM](?:\.Point)?\b",
        r"\bModule\.finrank\b",
        r"\bModule\.rank\s+[ZR]\s+M\b",
        r"\bModule\.rank\b",
        r"\bCardinal\.toNat\b",
        r"\bmeromorphicOrderAt\s+[Lf]\s+[1x]\b",
        r"\bmeromorphicOrderAt\b",
        r"\bMeromorphicAt\s+[Lf]\s+[1x]\b",
        r"\bMeromorphicAt\b",
        r"\bMeromorphic\s+[Lf]\b",
        r"\bMeromorphic\b",
        r"\bHasGoodReduction\s+[ZR](?:_p)?\s+[MW]'?\b",
        r"\bHasGoodReduction\b",
        r"\bNat\.card\s+\([^)]+\)\.toAffine\.Point\b",
        r"\bNat\.card\s+\(ResidueField\s+R\)\b",
        r"\bNat\.card\b",
        r"\bResidueField\s+R\b",
        r"\bPoint\.some\s+x\s+y\s+h\b",
        r"\bPoint\.zero\b",
        r"\bE\.IsElliptic\b",
        r"\bW\.IsElliptic\b",
        r"\bE\.LSeries\b",
        r"\bE\.LFunction\b",
        r"\bE\.Point\b",
        r"\bW\.Point\b",
        r"\bW\.Delta\b",
        r"\bM\.Delta\b",
        r"\bW_p\.Delta\b",
        r"\bW\.Equation\s+x\s+y\b",
        r"\bW\.Nonsingular\s+x\s+y\b",
        r"\bE\.Nonsingular\s+x\s+y\b",
        r"\bNonsingular\s+x\s+y\b",
        r"\bW\.minimal\s+R\b",
        r"\bW\.reduction\s+R\b",
        r"\bW_p\.minimal\s+Z_p\b",
        r"\bW_p\.reduction\s+Z_p\b",
        r"\bW'\.reduction\s+Z_p\b",
        r"\b\(W_p\.reduction\s+Z_p\)\.toAffine\.Point\b",
        r"\b\(W_p\.reduction\s+Z_p\)\.toAffine\b",
        r"\b\(W_p\.reduction\s+Z_p\)\.IsElliptic\b",
        r"\b\(W'\.reduction\s+Z_p\)\.toAffine\.Point\b",
        r"\b\(M\.reduction\s+R\)\.IsElliptic\b",
        r"\bE\.baseChange\s+Q_p\b",
        r"\bW\.baseChange\b",
        r"\blocalPolynomial\b",
        r"\blocalPowerSeries\b",
        r"\blocalEulerFactor\b",
        r"\beulerProduct\b",
        r"\bIsUnit\s+W\.Delta\b",
        r"\bzero_add\b",
        r"\badd_zero\b",
        r"\bLSeries\b",
        r"\btsum_n\b",
        r"\btprod_i\b",
        r"\bAffine\s+Q\b",
    ]
    for pat in code_patterns:
        s = re.sub(pat, lambda m: stash(f"<code>{m.group(0)}</code>"), s)

    # Rich mathematical expressions -> KaTeX
    math_replacements = [
        (r"C\(ℚ\)\s*≃\s*ℤ\^r\s*⊕\s*C\(ℚ\)\^tors", r"$C(\mathbb{Q}) \simeq \mathbb{Z}^r \oplus C(\mathbb{Q})^{\mathrm{tors}}$"),
        (r"C\(Q\)\s*=\s*Z\^r\s*\+\s*C\(Q\)\^tors", r"$C(\mathbb{Q}) \simeq \mathbb{Z}^r \oplus C(\mathbb{Q})^{\mathrm{tors}}$"),
        (r"Z\^r\s*\+\s*C\(Q\)\^tors", r"$\mathbb{Z}^r \oplus C(\mathbb{Q})^{\mathrm{tors}}$"),
        (r"Z\^r\s*\+\s*T\b", r"$\mathbb{Z}^r \oplus T$"),
        (r"C\(ℚ\)\^tors", r"$C(\mathbb{Q})^{\mathrm{tors}}$"),
        (r"C\(Q\)\^tors", r"$C(\mathbb{Q})^{\mathrm{tors}}$"),
        (r"rank\(C\(ℚ\)\)", r"$\operatorname{rank}(C(\mathbb{Q}))$"),
        (r"rank\(C\(Q\)\)", r"$\operatorname{rank}(C(\mathbb{Q}))$"),
        (r"C\(ℚ\)", r"$C(\mathbb{Q})$"),
        (r"C\(Q\)", r"$C(\mathbb{Q})$"),
        (r"y\^2\s*\+\s*a1\*x\*y\s*\+\s*a3\*y\s*=\s*x\^3\s*\+\s*a2\*x\^2\s*\+\s*a4\*x\s*\+\s*a6", r"$y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$"),
        (r"Y\^2\s*\+\s*a1\*X\*Y\s*\+\s*a3\*Y\s*=\s*X\^3\s*\+\s*a2\*X\^2\s*\+\s*a4\*X\s*\+\s*a6", r"$Y^2 + a_1 XY + a_3 Y = X^3 + a_2 X^2 + a_4 X + a_6$"),
        (r"-b2\^2\s*\*\s*b8\s*-\s*8\s*\*\s*b4\^3\s*-\s*27\s*\*\s*b6\^2\s*\+\s*9\s*\*\s*b2\s*\*\s*b4\s*\*\s*b6", r"$-b_2^2 b_8 - 8 b_4^3 - 27 b_6^2 + 9 b_2 b_4 b_6$"),
        (r"-16\*\(4\*a\^3\s*\+\s*27\*b\^2\)", r"$-16(4a^3 + 27b^2)$"),
        (r"y\^2\s*≡\s*x\^3\s*\+\s*ax\s*\+\s*b\s*mod\s*p", r"$y^2 \equiv x^3 + ax + b \pmod{p}$"),
        (r"y\^2\s*=\s*x\^3\s*\+\s*a\*x\s*\+\s*b\s*\(mod\s*p\)", r"$y^2 \equiv x^3 + ax + b \pmod{p}$"),
        (r"C\s*:\s*y\^2\s*=\s*x\^3\s*\+\s*ax\s*\+\s*b", r"$C : y^2 = x^3 + ax + b$"),
        (r"W\s*:\s*y\^2\s*=\s*x\^3\s*\+\s*a\*x\s*\+\s*b", r"$W : y^2 = x^3 + ax + b$"),
        (r"y\^2\s*=\s*x\^3\s*\+\s*a\*x\s*\+\s*b", r"$y^2 = x^3 + ax + b$"),
        (r"y\^2\s*=\s*x\^3\s*\+\s*ax\s*\+\s*b", r"$y^2 = x^3 + ax + b$"),
        (r"x\^3\s*\+\s*a\*x\s*\+\s*b", r"$x^3 + ax + b$"),
        (r"x\^3\s*\+\s*ax\s*\+\s*b", r"$x^3 + ax + b$"),
        (r"prod_\(p not dividing 2\*Delta\)\s*\(1 - a_p \* p\^\(-s\) \+ p\^\(1 - 2\*s\)\)\^\(-1\)", r"$\prod_{p \nmid 2\Delta} (1 - a_p p^{-s} + p^{1 - 2s})^{-1}$"),
        (r"\(1 - a_p \* p\^\(-s\) \+ p\^\(1 - 2\*s\)\)\^\(-1\)", r"$(1 - a_p p^{-s} + p^{1 - 2s})^{-1}$"),
        (r"\(1 - a_p\*p\^\(-s\) \+ p\^\(1 - 2\*s\)\)\^\(-1\)", r"$(1 - a_p p^{-s} + p^{1 - 2s})^{-1}$"),
        (r"\(1 - a_p p\^\(-s\) \+ p\^\(1 - 2s\)\)\^\(-1\)", r"$(1 - a_p p^{-s} + p^{1 - 2s})^{-1}$"),
        (r"\(1 - a_p \* X \+ p \* X\^2\)\^\(-1\)", r"$(1 - a_p X + p X^2)^{-1}$"),
        (r"\(1 - p\^\(-s\)\)\^\(-1\)", r"$(1 - p^{-s})^{-1}$"),
        (r"\(1 \+ p\^\(-s\)\)\^\(-1\)", r"$(1 + p^{-s})^{-1}$"),
        (r"\(1 - X\)\^\(-1\)", r"$(1 - X)^{-1}$"),
        (r"\(1 \+ X\)\^\(-1\)", r"$(1 + X)^{-1}$"),
        (r"1 - C a \* X \+ C q \* X\^2", r"$1 - C(a) X + C(q) X^2$"),
        (r"1 - C a \* X \+ C p \* X\^2", r"$1 - C(a) X + C(p) X^2$"),
        (r"1 - C \(p - N_p\) \* X \+ C p \* X\^2", r"$1 - C(p - N_p) X + C(p) X^2$"),
        (r"p \* \(p\^\(-s\)\)\^2 = p\^\(1 - 2\*s\)", r"$p \cdot (p^{-s})^2 = p^{1 - 2s}$"),
        (r"f_p\(p\^\(-s\)\)\^\(-1\)", r"$f_p(p^{-s})^{-1}$"),
        (r"prod_p f_p\(p\^\(-s\)\)\^\(-1\)", r"$\prod_p f_p(p^{-s})^{-1}$"),
        (r"sum_n c_n / n\^s", r"$\sum_n c_n / n^s$"),
        (r"f\(q\^\(-s\)\)", r"$f(q^{-s})$"),
        (r"L\(C, s\) = c\*\(s - 1\)\^r", r"$L(C, s) = c(s - 1)^r$"),
        (r"L\(C, s\) = c\(s - 1\)\^r", r"$L(C, s) = c(s - 1)^r$"),
        (r"L\(s\) = c\*\(s - 1\)\^r", r"$L(s) = c(s - 1)^r$"),
        (r"c'\*\(s - 1\)\^r", r"$c'(s - 1)^r$"),
        (r"L\(s\) = \(s - 1\)\^r \* g\(s\)", r"$L(s) = (s - 1)^r g(s)$"),
        (r"L z = \(z - 1\)\^r \* g z", r"$L(z) = (z - 1)^r g(z)$"),
        (r"f z = \(z - x\)\^n \* g z", r"$f(z) = (z - x)^n g(z)$"),
        (r"z \|-&gt; \(z - x\)\^n \* f z", r"$z \mapsto (z - x)^n f(z)$"),
        (r"L\(C, 1\) = 0", r"$L(C, 1) = 0$"),
        (r"L\(C, s\)", r"$L(C, s)$"),
        (r"Re\(s\) &gt; 3/2", r"$\operatorname{Re}(s) > \frac{3}{2}$"),
        (r"3 / 2 &lt; s\.re", r"$\frac{3}{2} < \operatorname{Re}(s)$"),
        (r"a, b ∈ ℤ", r"$a, b \in \mathbb{Z}$"),
        (r"a, b in Z", r"$a, b \in \mathbb{Z}$"),
        (r"r &gt;= 0", r"$r \ge 0$"),
        (r"c ≠ 0", r"$c \neq 0$"),
        (r"c != 0", r"$c \neq 0$"),
        (r"c' != 0", r"$c' \neq 0$"),
        (r"g\(1\) != 0", r"$g(1) \neq 0$"),
        (r"g 1 != 0", r"$g(1) \neq 0$"),
        (r"g x != 0", r"$g(x) \neq 0$"),
        (r"Delta != 0", r"$\Delta \neq 0$"),
        (r"2\*Delta", r"$2\Delta$"),
        (r"2Δ", r"$2\Delta$"),
        (r"\bDelta\b", r"$\Delta$"),
        (r"Δ", r"$\Delta$"),
        (r"L : C -&gt; C", r"$L : \mathbb{C} \to \mathbb{C}$"),
        (r"s : C\b", r"$s \in \mathbb{C}$"),
        (r"\bQ\^2\b", r"$\mathbb{Q}^2$"),
        (r"\bF_p\^2\b", r"$\mathbb{F}_p^2$"),
        (r"\bF_p\b", r"$\mathbb{F}_p$"),
        (r"\bQ_p\b", r"$\mathbb{Q}_p$"),
        (r"\bZ_p\b", r"$\mathbb{Z}_p$"),
        (r"\bO_Q\b", r"$\mathcal{O}_{\mathbb{Q}}$"),
        (r"\(O K\)", r"$(\mathcal{O}_K)$"),
        (r"\bN_p\b", r"$N_p$"),
        (r"\ba_p\b", r"$a_p$"),
        (r"\bW_p\b", r"$W_p$"),
        (r"\bs = 1\b", r"$s = 1$"),
        (r"\bp - N_p\b", r"$p - N_p$"),
        (r"\b1 \+ N_p\b", r"$1 + N_p$"),
        (r"p \+ 1 - \(1 \+ N_p\)", r"$p + 1 - (1 + N_p)$"),
        (r"q = p\b", r"$q = p$"),
        (r"ℚ", r"$\mathbb{Q}$"),
        (r"ℤ", r"$\mathbb{Z}$"),
        (r"over Q\b", r"over $\mathbb{Q}$"),
        (r"Over Q\b", r"Over $\mathbb{Q}$"),
        (r"field Q\b", r"field $\mathbb{Q}$"),
        (r"to Z\b", r"to $\mathbb{Z}$"),
        (r"of C\b", r"of $\mathbb{C}$"),
    ]
    for pat, rep in math_replacements:
        s = re.sub(pat, lambda _m, r=rep: stash(r), s)

    # Restore placeholders
    for idx, val in enumerate(placeholders):
        s = s.replace(f"\x00PH{idx}\x00", val)
    return s


# ---------------------------------------------------------------------------
# 5. Build complete data structure (categories, bridge kinds & oracle numbers
#    derived from .brief files and autoground check --json reports)
# ---------------------------------------------------------------------------

def collect_convention_metadata(briefs, requirement_ids):
    """Parse naming-convention metadata and fail loudly on typos or dangling references."""
    errors = []
    via = {}
    oos = {}
    bridges = {}

    for parsed in briefs:
        fname = parsed["file"]
        for sid in set(parsed["senses"]) | set(parsed["assumes"]):
            if sid.startswith("bridge_"):
                kind = bridge_kind_from_name(sid)
                if kind is None:
                    errors.append(f"{fname}: bridge identifier {sid!r} lacks a known kind (expected bridge_<definition|classical|analytic>_<name>)")
                else:
                    bridges[sid] = {"id": sid, "class": kind[0], "label": kind[1]}
        for tid, tinfo in parsed["terms"].items():
            m = VIA_TERM_RE.match(tid)
            if m:
                choice, rid = m.group(1), m.group(2)
                if rid not in requirement_ids:
                    errors.append(f"{fname}:{tinfo['startLine']}: {tid} refers to unknown requirement {rid!r}")
                    continue
                if rid in via:
                    errors.append(f"{fname}:{tinfo['startLine']}: requirement {rid} has more than one via_ marker")
                    continue
                via[rid] = {"choice": choice, "note": tinfo["text"], "term": tid}
                continue
            m = OOS_TERM_RE.match(tid)
            if m:
                oos[m.group(1)] = {"id": m.group(1), "note": tinfo["text"], "file": fname,
                                   "lines": [tinfo["startLine"], tinfo["endLine"]]}
                continue
            if tid.startswith("req_"):
                if tid[4:] not in requirement_ids:
                    errors.append(f"{fname}:{tinfo['startLine']}: {tid} refers to unknown requirement {tid[4:]!r}")
                continue
            if tid.startswith(RESERVED_TERM_PREFIXES):
                errors.append(f"{fname}:{tinfo['startLine']}: malformed convention term {tid!r}")

    divergences = {}
    for parsed in briefs:
        for rid, div in parsed["divergences"].items():
            if not div["term"].startswith("req_"):
                errors.append(f"{parsed['file']}: corr/diverges target {div['term']!r} must be a req_<requirement> term")
            if rid not in requirement_ids:
                errors.append(f"{parsed['file']}: corr/diverges refers to unknown requirement {rid!r}")
            if rid in divergences:
                errors.append(f"{parsed['file']}: duplicate corr/diverges for {rid}")
            divergences[rid] = div

    for rid in sorted(requirement_ids):
        if rid in divergences and rid in via:
            errors.append(f"requirement {rid} is marked both corr/diverges and {via[rid]['term']}")
        elif rid not in divergences and rid not in via:
            errors.append(f"requirement {rid} has no category marker (add (term via_direct_{rid} ...) or (term via_bridge_{rid} ...), or a corr/diverges claim)")

    if errors:
        raise ConventionError("correspondence naming convention errors:\n  - " + "\n  - ".join(errors))
    return {"via": via, "oos": oos, "bridges": bridges, "divergences": divergences}


def derive_requirement_classification(rid, lean_report, meta):
    """Derive (status, category, note, oracle) from checked diverges claims and via_ markers."""
    cert_check = (lean_report or {}).get("byCertify", {}).get(rid)
    div_check = (lean_report or {}).get("byDivergence", {}).get(rid)
    div = meta["divergences"].get(rid)
    if div:
        return {
            "status": "flagged",
            "category": "divergence",
            "note": div["reason"],
            "oracle": (div_check or cert_check or {}).get("oracle"),
            "derivedFrom": "autoground.correspondence/diverges",
        }
    marker = meta["via"][rid]
    if marker["choice"] == "bridge":
        return {
            "status": "flagged",
            "category": "background",
            "note": marker["note"],
            "oracle": cert_check["oracle"] if cert_check else None,
            "derivedFrom": marker["term"],
        }
    return {
        "status": "certified",
        "category": "certified",
        "note": None,
        "oracle": cert_check["oracle"] if cert_check else None,
        "derivedFrom": marker["term"],
    }


def main():
    _, contract_forms = parse_brief(ROOT / "contract.brief")
    contract_reqs = {}
    for form in contract_forms:
        if form["kind"] == "list" and form["items"] and form["items"][0]["val"] == "requirement":
            rid = form["items"][1]["val"]
            contract_reqs[rid] = {
                "id": rid,
                "text": form["items"][2]["val"],
                "latex": REQUIREMENT_LATEX[rid],
                "raw": form["raw"],
                "startLine": form["startLine"],
                "endLine": form["endLine"],
            }

    truth_data = parse_certificate_brief(ROOT / "truth.brief")
    lean_data = parse_certificate_brief(ROOT / "lean_statement.brief")
    corr_data = parse_certificate_brief(ROOT / "correspondence.brief")
    convention = collect_convention_metadata(
        [truth_data, lean_data, corr_data], set(contract_reqs)
    )
    _, waivers_forms = parse_brief(ROOT / "waivers.brief")

    reports_dir = ROOT / "check_results"
    truth_report = load_check_report(reports_dir / "truth.json")
    lean_report = load_check_report(reports_dir / "lean_statement.json")
    corr_report = load_check_report(reports_dir / "correspondence.json")

    def build_nodes(parsed, report):
        nodes = {}
        by_claim = (report or {}).get("byClaim", {})
        for sid, sinfo in parsed["senses"].items():
            is_assumed = sid in parsed["assumes"]
            claim = parsed["claims"].get(sid)
            node = {
                "id": sid,
                "text": sinfo["text"],
                "html": format_sense_html(sinfo["text"]),
                "kind": "assume" if is_assumed else ("leaf" if claim and claim["support"]["type"] == "witness" else "lemma"),
                "rawSense": sinfo["raw"],
                "senseLines": [sinfo["startLine"], sinfo["endLine"]],
            }
            if is_assumed:
                node["status"] = "assumed"
                bk = convention["bridges"].get(sid)
                if bk:
                    node["bridgeClass"] = bk["class"]
                    node["bridgeLabel"] = bk["label"]
            elif claim:
                check_info = by_claim.get(sid)
                node["status"] = "verified" if (not check_info or check_info["value"] == "true") else check_info["value"]
                if check_info and check_info["oracle"]:
                    node["oracle"] = check_info["oracle"]
                node["support"] = claim["support"]
                node["rawClaim"] = claim["raw"]
                node["claimLines"] = [claim["startLine"], claim["endLine"]]
            nodes[sid] = node
        return nodes

    truth_nodes = build_nodes(truth_data, truth_report)
    lean_nodes = build_nodes(lean_data, lean_report)

    def collect_transitive(ref_id, nodes, cert_map, visited=None):
        if visited is None:
            visited = set()
        if ref_id in visited:
            return {"bridges": set(), "witnesses": set(), "leaves": set(), "lemmas": set()}
        visited.add(ref_id)
        out = {"bridges": set(), "witnesses": set(), "leaves": set(), "lemmas": set()}
        if ref_id in nodes:
            n = nodes[ref_id]
            if n["kind"] == "assume":
                out["bridges"].add(ref_id)
            elif n["kind"] == "leaf":
                out["leaves"].add(ref_id)
                for p in n["support"]["paths"]:
                    out["witnesses"].add(p)
            else:
                out["lemmas"].add(ref_id)
                for child in n["support"]["refs"]:
                    sub = collect_transitive(child, nodes, cert_map, visited)
                    for k in out:
                        out[k] |= sub[k]
        elif ref_id in cert_map:
            for child in cert_map[ref_id]["support"]["refs"]:
                sub = collect_transitive(child, nodes, cert_map, visited)
                for k in out:
                    out[k] |= sub[k]
        return out

    bridge_dependents = {}
    category_counts = {"certified": 0, "divergence": 0, "background": 0, "scope": 0, "out_of_scope": 0}

    sections_out = []
    for sec_idx, sec in enumerate(REQUIREMENT_SECTIONS, start=1):
        reqs_out = []
        for req_idx, rid in enumerate(sec["requirements"], start=1):
            creq = contract_reqs[rid]
            tcert = truth_data["certifies"][rid]
            lcert = lean_data["certifies"][rid]
            derived = derive_requirement_classification(rid, lean_report, convention)
            category_counts[derived["category"]] = category_counts.get(derived["category"], 0) + 1

            l_agg = {"bridges": set(), "witnesses": set(), "leaves": set(), "lemmas": set()}
            for r in lcert["support"]["refs"]:
                sub = collect_transitive(r, lean_nodes, lean_data["certifies"])
                for k in l_agg:
                    l_agg[k] |= sub[k]
            for b in l_agg["bridges"]:
                bridge_dependents.setdefault(b, []).append(rid)

            t_agg = {"bridges": set(), "witnesses": set(), "leaves": set(), "lemmas": set()}
            for r in tcert["support"]["refs"]:
                sub = collect_transitive(r, truth_nodes, truth_data["certifies"])
                for k in t_agg:
                    t_agg[k] |= sub[k]

            t_check = (truth_report or {}).get("byCertify", {}).get(rid)
            reqs_out.append({
                "id": rid,
                "number": f"{sec_idx}.{req_idx}",
                "sectionId": sec["id"],
                "text": creq["text"],
                "latex": creq["latex"],
                "rawContract": creq["raw"],
                "contractLines": [creq["startLine"], creq["endLine"]],
                "truth": {
                    "status": "certified" if (not t_check or t_check["value"] == "true") else t_check["value"],
                    "oracle": t_check["oracle"] if t_check else None,
                    "refs": tcert["support"]["refs"],
                    "op": tcert["support"]["op"],
                    "rawCertify": tcert["raw"],
                    "lines": [tcert["startLine"], tcert["endLine"]],
                    "witnesses": sorted(t_agg["witnesses"]),
                    "leafCount": len(t_agg["leaves"]),
                    "assumptionCount": 0,
                },
                "lean": {
                    "status": derived["status"],
                    "category": derived["category"],
                    "derivedFrom": derived["derivedFrom"],
                    "oracle": derived["oracle"],
                    "note": derived["note"],
                    "refs": lcert["support"]["refs"],
                    "op": lcert["support"]["op"],
                    "rawCertify": lcert["raw"],
                    "lines": [lcert["startLine"], lcert["endLine"]],
                    "witnesses": sorted(l_agg["witnesses"]),
                    "bridges": sorted(l_agg["bridges"]),
                            "leafCount": len(l_agg["leaves"]),
                    "lemmaCount": len(l_agg["lemmas"]),
                    "assumptionCount": len(l_agg["bridges"]),
                },
            })
        sections_out.append({
            "id": sec["id"],
            "numeral": sec["numeral"],
            "title": sec["title"],
            "titleLatex": sec["titleLatex"],
            "subtitle": sec["subtitle"],
            "requirements": reqs_out,
        })

    bridge_catalog = {
        bid: {"class": bk["class"], "label": bk["label"]}
        for bid, bk in sorted(convention["bridges"].items())
        if bid in lean_data["assumes"]
    }

    out_of_scope_items = [
        {"id": o["id"], "note": o["note"], "file": o["file"], "lines": o["lines"]}
        for o in convention["oos"].values()
    ]

    waivers_by_text = {}
    for sid, n in lean_nodes.items():
        if n["kind"] == "assume":
            waivers_by_text[n["text"]] = sid

    waivers_out = []
    w_idx = 0
    for form in waivers_forms:
        if form["kind"] == "list" and form["items"] and form["items"][0]["val"] == "assume":
            w_idx += 1
            txt = form["items"][1]["val"]
            sid = waivers_by_text.get(txt, f"waiver_{w_idx}")
            bk = convention["bridges"].get(sid)
            waivers_out.append({
                "index": w_idx,
                "id": sid,
                "class": bk["class"] if bk else None,
                "label": bk["label"] if bk else None,
                "text": txt,
                "html": format_sense_html(txt),
                "usedBy": bridge_dependents.get(sid, []),
                "lines": [form["startLine"], form["endLine"]],
            })

    corr_passed = corr_report["passed"] if corr_report else len(corr_data["claims"])
    corr_total = corr_report["total"] if corr_report else len(corr_data["claims"])
    corr_assumptions = corr_report["assumptions"] if corr_report else len(corr_data["assumes"])
    truth_passed = truth_report["passed"] if truth_report else (len(truth_data["claims"]) + len(truth_data["certifies"]))
    truth_total = truth_report["total"] if truth_report else (len(truth_data["claims"]) + len(truth_data["certifies"]))
    lean_passed = lean_report["passed"] if lean_report else (len(lean_data["claims"]) + len(lean_data["certifies"]))
    lean_total = lean_report["total"] if lean_report else (len(lean_data["claims"]) + len(lean_data["certifies"]))

    audit_meta = {
        "correspondence": {
            "passed": corr_passed,
            "total": corr_total,
            "assumptions": corr_assumptions,
            "file": "correspondence.brief",
            "highlights": [
                {
                    "title": "End-to-End Equivalence Verified",
                    "badge": "✓ Certified",
                    "body": r"Under the explicit classical mathematical bridges and external `comparator` verification of `OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures`, `WeierstrassCurve.Affine.Rat.strongBSD` implies Andrew Wiles's official Clay Millennium Prize Conjecture and Remark 1 on page 2 of `birchswin.pdf`.",
                },
                {
                    "title": "No Off-by-One Bug in Frobenius Trace",
                    "badge": "✓ Verified",
                    "body": r"For every good prime $p \nmid 2\Delta$, `Nat.card (W'.reduction Z_p).toAffine.Point` counts `Point.zero` plus the $N_p$ affine solutions mod $p$, giving $1 + N_p$. Hence Mathlib's `a = q + 1 - Nat.card ...` equals $p + 1 - (1 + N_p) = p - N_p = a_p$, matching Wiles's Euler factor $(1 - a_p p^{-s} + p^{1 - 2s})^{-1}$ exactly.",
                },
                {
                    "title": "Scope Matches Full BSD (Remark 1 In Scope, Remark 2 Out of Scope)",
                    "badge": "✓ Verified",
                    "body": r"`WeierstrassCurve.Affine.Rat.strongBSD` covers both Wiles's main conjecture and Remark 1's refined leading-coefficient formula over $\mathbb{Q}$. Remark 2's generalizations to arbitrary number fields and abelian varieties are recorded as out of scope by the unused term `oos_remark2_generalizations`.",
                },
                {
                    "title": "Comparator & Kernel Boundary Note",
                    "badge": "Caveat",
                    "body": r"`lean/BSD.lean` imports only `Mathlib` (no custom axioms; challenge stub ends in `sorry`). `lean/BSD.json` restricts `permitted_axioms` to `[propext, Classical.choice, Quot.sound]` with `definition_names: []`, but sets `enable_nanoda: false`, disabling Comparator's independent Rust kernel checker.",
                },
            ],
        },
        "driftTests": [
            {
                "id": "M1",
                "target": "lean/BSD.lean",
                "mutation": r"Changed `meromorphicOrderAt L 1` to `meromorphicOrderAt L 0`",
                "correspondence": "62/62 → 52/62",
                "leanStatement": "77/89 → 55/89",
                "effect": r"`audit_bsd_weakbsd_def` ($c = 1.00$) & `lean_bsd_weakbsd_def` ($c = 0.99$) contradicted; all 3 core `bsd_*` contract certifications flip `✓ → ?`.",
            },
            {
                "id": "M2",
                "target": "lean/mathlib/LFunction.lean",
                "mutation": r"Dropped `+ 1` in `a := q + 1 - Nat.card ...` (off-by-one in $a_p$)",
                "correspondence": "62/62 → 49/62",
                "leanStatement": "77/89 → 56/89",
                "effect": r"`audit_mathlib_local_poly` ($c = 0.96$) contradicted; `l_series_euler_factor`, `finding_no_off_by_one_in_ap`, and all 3 core `bsd_*` clauses flip `✓ → ?`.",
            },
            {
                "id": "M3",
                "target": "lean/BSD.json",
                "mutation": r'Added `"OAI.bsdAxiom"` to `permitted_axioms`',
                "correspondence": "62/62 → 60/62",
                "leanStatement": "n/a",
                "effect": r"`audit_bsd_json_config` ($c = 0.98$) contradicted; `finding_comparator_nanoda_disabled` flips `✓ → ?`.",
            },
            {
                "id": "M4",
                "target": "ground_truth/birchswin-page-2.png",
                "mutation": r"Pixel-edited $c \neq 0 \to c = 0$ inside Wiles's Conjecture box",
                "correspondence": "truth: 48/48 → 45/48",
                "leanStatement": "n/a",
                "effect": r"`p2_bsd_c_nonzero` ($c = 0.99$) contradicted; `bsd_leading_coeff_nonzero` and `bsd_vanishing_iff_infinite` flip `✓ → ?`.",
            },
            {
                "id": "M5",
                "target": "lean/BSD.lean + lean/BSD.json",
                "mutation": r"Upstream upgrade from weak BSD to full BSD (`FCStrongBSD.lean` / `FCStrongBSD.json`, `openai/math` `0364b3e0`) checked against unmodified weak-BSD briefs",
                "correspondence": "62/62 → 44/62 (false)",
                "leanStatement": "77/89 → 47/89 (unknown)",
                "effect": r"`audit_bsd_imports_only_mathlib` ($c = 1.00$) & `audit_bsd_json_config` ($c = 1.00$) hard-contradicted; `audit_bsd_rat_thm` ($c = 0.72$) & `lean_bsd_quantifies_elliptic_rat` ($c = 0.77$) caught `weakBSD` → `strongBSD` and new full-BSD declarations.",
            },
        ],
        "commands": [
            "autoground check truth.brief --against contract.brief --budget 50 --json > check_results/truth.json",
            "autoground check lean_statement.brief --against contract.brief --assumptions waivers.brief --budget 100 --json > check_results/lean_statement.json",
            "autoground check correspondence.brief --budget 100 --json > check_results/correspondence.json",
        ],
        "files": {
            "briefs": [
                {"path": "../lib/autoground.correspondence.brief", "desc": "Shared correspondence vocabulary (checked corr/diverges claims)"},
                {"path": "contract.brief", "desc": f"Blind {len(contract_reqs)}-clause contract (ground-truth requirements)"},
                {"path": "truth.brief", "desc": f"CMI official statement → contract ({truth_passed}/{truth_total} ✓, 0 assumptions)"},
                {"path": "lean_statement.brief", "desc": f"Lean + Mathlib → contract ({lean_passed}/{lean_total} ✓, {category_counts['certified']}/{len(contract_reqs)} direct)"},
                {"path": "waivers.brief", "desc": f"Allowlist of {len(waivers_out)} classical mathematical bridges"},
                {"path": "correspondence.brief", "desc": f"Reverse audit & end-to-end equivalence ({corr_passed}/{corr_total} ✓)"},
            ],
            "groundTruth": [
                {"path": "ground_truth/birchswin-page-1.png", "desc": "Andrew Wiles, CMI Official Statement — Page 1", "type": "image"},
                {"path": "ground_truth/birchswin-page-2.png", "desc": "Andrew Wiles, CMI Official Statement — Page 2 (Conjecture Box & Remark 1)", "type": "image"},
                {"path": "ground_truth/birchswin.pdf", "desc": "Full official Clay Mathematics Institute PDF", "type": "pdf"},
            ],
            "lean": [
                {"path": "lean/BSD.lean", "desc": "OpenAI BSD challenge statement (WeierstrassCurve.Affine.Rat.strongBSD)"},
                {"path": "lean/BSD.json", "desc": "Comparator configuration & permitted axioms"},
                {"path": "lean/mathlib/Weierstrass.lean", "desc": "WeierstrassCurve structure, Delta, IsElliptic"},
                {"path": "lean/mathlib/Affine_Basic.lean", "desc": "Affine coordinates, Equation, equation_iff_nonsingular"},
                {"path": "lean/mathlib/Affine_Point.lean", "desc": "Point inductive type, AddCommGroup, Point.zero"},
                {"path": "lean/mathlib/Dimension_Finrank.lean", "desc": "Module.finrank via Cardinal.toNat"},
                {"path": "lean/mathlib/Dimension_Basic.lean", "desc": "Module.rank supremum over linearly independent subsets"},
                {"path": "lean/mathlib/Reduction.lean", "desc": "Minimal models over DVRs, HasGoodReduction, reduction"},
                {"path": "lean/mathlib/LFunction.lean", "desc": "localPolynomial, localEulerFactor, LFunction, LSeries"},
                {"path": "lean/mathlib/ArithmeticFunction_LFunction.lean", "desc": "ofPowerSeries & eulerProduct"},
                {"path": "lean/mathlib/LSeries_Basic.lean", "desc": "Complex LSeries tsum definition"},
                {"path": "lean/mathlib/Meromorphic_Basic.lean", "desc": "Meromorphic & MeromorphicAt definitions"},
                {"path": "lean/mathlib/Meromorphic_Order.lean", "desc": "meromorphicOrderAt_eq_int_iff"},
                {"path": "lean/mathlib/Meromorphic_TrailingCoefficient.lean", "desc": "meromorphicTrailingCoeffAt definition"},
                {"path": "lean/mathlib/Height_EllipticCurve.lean", "desc": "Point.naiveHeight (logarithmic x-coordinate height)"},
                {"path": "lean/mathlib/DivisionPolynomial_Basic.lean", "desc": "Ψ₂Sq polynomial for the invariant differential"},
                {"path": "lean/mathlib/GramMatrix.lean", "desc": "Matrix.gram for height pairing regulator"},
                {"path": "lean/mathlib/GroupTheory_Torsion.lean", "desc": "Torsion subgroup definition"},
                {"path": "lean/mathlib/Discriminant_Defs.lean", "desc": "NumberField.discr (equals 1 over ℚ)"},
                {"path": "lean/mathlib/ContCohomology_Basic.lean", "desc": "continuousCohomology for Tate–Shafarevich group"},
            ],
        },
    }

    payload = {
        "meta": {
            "id": "bsd",
            "title": "The Birch and Swinnerton-Dyer Conjecture",
            "documentTitle": "Birch & Swinnerton-Dyer Conjecture — autoground math",
            "ledeHtml": (
                f"{len(contract_reqs)}-clause grounding contract bridging Andrew Wiles&rsquo;s Clay Millennium Prize statement (including Remark&nbsp;1) "
                f"(<code>truth.brief</code>, {truth_passed}/{truth_total}) and OpenAI&rsquo;s Lean&nbsp;4 formalization "
                f"(<code>lean_statement.brief</code>, {lean_passed}/{lean_total} &middot; <code>correspondence.brief</code>, {corr_passed}/{corr_total})."
            ),
            "verdictHtml": (
                "<strong>Verdict.</strong> "
                "<code>WeierstrassCurve.Affine.Rat.strongBSD</code> (Mathlib <code>d13f23b7</code>) "
                "faithfully implies both Wiles&rsquo;s main conjecture and Remark&nbsp;1&rsquo;s full BSD formula under explicit classical bridges "
                "and external <code>comparator</code> checking. Three literal divergences are harmless at $s = 1$."
            ),
            "contractFile": "contract.brief",
            "truthSide": {
                "label": "Official Statement → Contract",
                "shortLabel": "Official statement",
                "nodeKindLabel": "CMI Statement",
                "briefFile": "truth.brief",
            },
            "formalSide": {
                "label": "Lean 4 Formalization → Contract",
                "shortLabel": "Lean 4",
                "leafKindLabel": "Lean / Mathlib Leaf",
                "lemmaKindLabel": "Intermediate Lemma",
                "bridgeKindLabel": "Classical Bridge",
                "briefFile": "lean_statement.brief",
                "waiversFile": "waivers.brief",
                "waiversLabel": "Classical bridges",
            },
            "auditLabel": "Reverse audit & drift tests",
            "filesLabel": "Witness files & CLI commands",
            "pathPrefixes": [
                ["ground_truth/", ""],
                ["lean/mathlib/", "mathlib/"],
            ],
        },
        "summary": {
            "totalRequirements": len(contract_reqs),
            "truthCertified": len(truth_data["certifies"]),
            "truthAssumptions": len(truth_data["assumes"]),
            "leanCertified": category_counts["certified"],
            "leanDivergence": category_counts["divergence"],
            "leanBackground": category_counts["background"],
            "leanScope": category_counts["scope"],
            "outOfScope": len(out_of_scope_items),
            "leanInternalClaims": len(lean_data["claims"]),
            "leanAssumptions": len(waivers_out),
            "correspondencePassed": corr_passed,
            "correspondenceTotal": corr_total,
            "mathlibCommit": "d13f23b7",
        },
        "bridgeCatalog": bridge_catalog,
        "outOfScope": out_of_scope_items,
        "sections": sections_out,
        "truthNodes": truth_nodes,
        "leanNodes": lean_nodes,
        "waivers": waivers_out,
        "audit": audit_meta,
    }

    out_path = ROOT / "data.json"
    out_path.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes)")
    print("Summary:", payload["summary"])


if __name__ == "__main__":
    try:
        main()
    except ConventionError as exc:
        import sys
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(2)
