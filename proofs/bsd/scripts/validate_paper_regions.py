#!/usr/bin/env python3
"""Validate hardcoded BSD paper-claim region mappings against paper.html, data.json, and Lean sources."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REGIONS = ROOT / "paper_regions.json"
PAPER = ROOT / "paper.html"
DATA = ROOT / "data.json"


def fail(msg: str) -> None:
    print(f"ERROR: {msg}", file=sys.stderr)
    raise SystemExit(1)


def check_decl_keys(owner: str, keys: list, decls: dict) -> None:
    if not isinstance(keys, list):
        fail(f"{owner}: expected a list of declaration keys")
    for key in keys:
        if key not in decls:
            fail(f"{owner}: unknown lean declaration {key}")


def main() -> None:
    regions = json.loads(REGIONS.read_text(encoding="utf-8"))
    paper = PAPER.read_text(encoding="utf-8")
    data = json.loads(DATA.read_text(encoding="utf-8"))

    if regions.get("format") != "autoground.paper-claim-regions.v3":
        fail("unexpected region format")

    truth_ids = set((data.get("truthNodes") or {}).keys())
    lean_nodes = data.get("leanNodes") or {}
    req_ids = {
        req["id"]
        for sec in data.get("sections") or []
        for req in sec.get("requirements") or []
    }

    claims = regions.get("claims") or []
    claim_ids = [c["id"] for c in claims]
    if len(claim_ids) != len(set(claim_ids)):
        fail("duplicate claim ids in paper_regions.json")
    if set(claim_ids) != truth_ids:
        fail(f"claim ids do not match truthNodes: {sorted(set(claim_ids) ^ truth_ids)}")

    html_ids = set(re.findall(r'id="(claim-[^"]+)"', paper))
    html_claims = set(re.findall(r'data-claim="([^"]+)"', paper))

    decls = regions.get("leanDeclarations") or {}
    lean_files = {f["path"] for f in regions.get("leanFiles") or []}

    if "ratContext" not in decls:
        fail("missing ratContext theorem declaration")

    default_lean = regions.get("defaultLeanFile")
    if default_lean not in lean_files:
        fail("defaultLeanFile must be one of leanFiles")

    trust = regions.get("trustBoundary") or {}
    for key in ("mathlibCommit", "permittedAxioms", "challengeFile", "comparatorConfig", "summary", "details"):
        if key not in trust:
            fail(f"trustBoundary missing {key}")
    if not isinstance(trust.get("permittedAxioms"), list) or not trust["permittedAxioms"]:
        fail("trustBoundary.permittedAxioms must be a non-empty list")
    if not isinstance(trust.get("details"), list) or not trust["details"]:
        fail("trustBoundary.details must be a non-empty list")

    if "bridgeCatalog" in regions:
        fail("paper_regions.json must not carry bridgeCatalog; bridge kinds come from bridge_<kind>_<name> identifiers in the briefs")
    catalog = data.get("bridgeCatalog") or {}
    allowed_classes = {"definition", "classical", "analytic"}
    reverse = regions.get("reverseAudit") or {}
    clauses = reverse.get("clauses") or []
    if not clauses:
        fail("reverseAudit.clauses is required")
    coverage = reverse.get("paperCoverage") or {}
    if coverage.get("mappedClaims") != len(truth_ids) or coverage.get("totalClaims") != len(truth_ids):
        fail("reverseAudit.paperCoverage must match the extracted claim count")

    for claim in claims:
        cid = claim["id"]
        if "lean" in claim:
            fail(f"{cid}: legacy lean array should be replaced by theorem/definedBy")
        anchor = claim.get("htmlAnchor")
        if anchor != f"claim-{cid}":
            fail(f"{cid}: htmlAnchor should be claim-{cid}")
        if anchor not in html_ids:
            fail(f"{cid}: missing #{anchor} in paper.html")
        if cid not in html_claims:
            fail(f"{cid}: missing data-claim in paper.html")
        boxes = claim.get("boxes") or []
        if not boxes:
            fail(f"{cid}: no boxes")
        for box in boxes:
            for key in ("page", "x", "y", "w", "h"):
                if key not in box:
                    fail(f"{cid}: box missing {key}")
            if box["page"] not in (1, 2, 3, 4, 5):
                fail(f"{cid}: invalid page {box['page']}")
            for key in ("x", "y", "w", "h"):
                val = box[key]
                if not isinstance(val, (int, float)) or val < 0 or val > 1:
                    fail(f"{cid}: {key}={val} is not a page fraction")
            if box["x"] + box["w"] > 1.001 or box["y"] + box["h"] > 1.001:
                fail(f"{cid}: box exceeds page bounds")
        for req_id in claim.get("requirementIds") or []:
            if req_id not in req_ids:
                fail(f"{cid}: unknown requirement {req_id}")

        theorem = claim.get("theorem") or {}
        theorem_decls = theorem.get("decls") or []
        if not theorem_decls:
            fail(f"{cid}: theorem.decls is required")
        check_decl_keys(f"{cid}.theorem", theorem_decls, decls)
        for key in theorem_decls:
            if decls[key]["file"] != "lean/BSD.lean":
                fail(f"{cid}: theorem declaration {key} must live in lean/BSD.lean")
        if not isinstance(theorem.get("highlight"), list):
            fail(f"{cid}: theorem.highlight must be a list")
        if not theorem.get("note"):
            fail(f"{cid}: theorem.note is required")

        defined = claim.get("definedBy") or []
        if not defined:
            fail(f"{cid}: definedBy is required")
        check_decl_keys(f"{cid}.definedBy", defined, decls)
        for key in defined:
            if decls[key]["file"] == "lean/BSD.lean":
                fail(f"{cid}: definedBy declaration {key} must be a Mathlib definition")

        for bridge in claim.get("bridges") or []:
            if bridge not in lean_nodes:
                fail(f"{cid}: unknown bridge {bridge}")
            if bridge not in catalog:
                fail(f"{cid}: bridge {bridge} missing from bridgeCatalog")
        if not claim.get("bridgeNote"):
            fail(f"{cid}: bridgeNote is required")

    mapped_reqs = {r["id"] for r in regions.get("requirements") or []}
    if mapped_reqs != req_ids:
        fail(f"requirement map mismatch: {sorted(mapped_reqs ^ req_ids)}")

    for req in regions.get("requirements") or []:
        if "lean" in req:
            fail(f"{req['id']}: legacy lean array should be replaced by theorem/definedBy")
        for cid in req.get("claimIds") or []:
            if cid not in truth_ids:
                fail(f"{req['id']}: unknown claim {cid}")
        theorem = req.get("theorem") or {}
        check_decl_keys(f"{req['id']}.theorem", theorem.get("decls") or [], decls)
        check_decl_keys(f"{req['id']}.definedBy", req.get("definedBy") or [], decls)
        for bridge in req.get("bridges") or []:
            if bridge not in lean_nodes:
                fail(f"{req['id']}: unknown bridge {bridge}")

    for bridge_id, meta in catalog.items():
        if bridge_id not in lean_nodes:
            fail(f"bridgeCatalog unknown bridge {bridge_id}")
        if meta.get("class") not in allowed_classes:
            fail(f"bridgeCatalog {bridge_id} has invalid class")
        if not meta.get("label"):
            fail(f"bridgeCatalog {bridge_id} missing label")

    for clause in clauses:
        if not clause.get("id") or not clause.get("lean") or not clause.get("kind"):
            fail("reverseAudit clause missing id, kind, or lean")
        for cid in clause.get("claimIds") or []:
            if cid not in truth_ids:
                fail(f"reverseAudit {clause.get('id')}: unknown claim {cid}")

    for key, decl in decls.items():
        if "gloss" in decl and (not isinstance(decl["gloss"], str) or not decl["gloss"].strip()):
            fail(f"{key}: gloss must be a non-empty string")
        path = ROOT / decl["file"]
        if decl["file"] not in lean_files:
            fail(f"{key}: file {decl['file']} not listed in leanFiles")
        if not path.is_file():
            fail(f"{key}: missing {decl['file']}")
        lines = path.read_text(encoding="utf-8").splitlines()
        start, end = decl["startLine"], decl["endLine"]
        if start < 1 or end > len(lines) or start > end:
            fail(f"{key}: line range {start}-{end} outside {decl['file']} ({len(lines)} lines)")

    print(
        f"OK: {len(claims)} claims, {len(req_ids)} requirements, "
        f"{len(decls)} Lean declarations, {len(lean_files)} Lean files"
    )


if __name__ == "__main__":
    main()
