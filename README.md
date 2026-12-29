# autoground math

*A collection of lean proofs tied to their natural language problem statements, certified by
[autoground](https://autoground.org).*

AI agents use Lean and other proof assistants to [verify their
work](https://github.com/openai/math), including the recent resolution of several millennium
prize problems.

As the Lean community itself
[notes](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/),
accepting that a given theorem is correct "because it was checked in Lean" still requires a
little bit of diligence:

1. **Does the Lean statement match the informal statement?**
2. Does the code compile?
3. Does the code prove the theorem as stated?
4. Does the code exploit a bug in Lean’s official kernel?

This repository is entirely concerned with question (1).

One way to answer this question in the affirmative is to let an agent construct an
[informal proof](https://www.nikolasgoebel.com/2026/11/22/informal-verification.html), tying
every claim in the informal problem statement directly to the Lean code. This repository
contains a collection of such informal *certificates*, along with a UI to explore them.

## Proofs

| Proof | Informal Ground Truth | Formalization | Explorer |
| --- | --- | --- | --- |
| **Birch and Swinnerton-Dyer Conjecture** | Andrew Wiles, Clay Millennium Prize Problem (`proofs/bsd/ground_truth/birchswin.pdf`) | OpenAI `WeierstrassCurve.Affine.Rat.weakBSD` + Mathlib `d13f23b7` | [`proofs/bsd/`](proofs/bsd/README.md) |

## Correspondence Vocabulary Convention (`autoground.correspondence`)

Rather than hardcoding per-claim categories, notes, and bridge classifications in generator scripts, briefs can `:require` the shared namespace in [`proofs/lib/autoground.correspondence.brief`](proofs/lib/autoground.correspondence.brief):

```brief
(ns my.proof.lean
  (:require [my.proof.contract :refer :all]
            [autoground.correspondence :as corr]))
```

### What is inferred automatically vs. marked by authors

| Category | UI tone | How it is determined |
| --- | --- | --- |
| **Direct match** (`certified`) | Sage | **Inferred** when a contract requirement is certified on both sides with no direct waiver assumption on its `certify` form and no explicit `diverges` / `out_of_scope` claim. |
| **Bridge-backed** (`background`) | Slate-blue | **Inferred** when `certify` directly references an `assume` from `waivers.brief`. Authors optionally tag each waiver bridge's kind with `corr/definition_bridge`, `corr/classical_bridge`, or `corr/analytic_bridge`. |
| **Literal divergence** (`divergence`) | Amber | **Marked explicitly** with `(claim (corr/diverges req_<id> "<reason>") <support>)`, checked by `autoground check` like any other claim. |
| **Out of scope** (`out_of_scope`) | Muted / audit | **Marked explicitly** with `(claim (corr/out_of_scope oos_<id> "<reason>") <support>)` for paper content deliberately omitted from the formalization (e.g., Wiles's Remark 2 on number fields and abelian varieties). |

### How the explorer consumes it

1. Run `autoground check ... --json` for each brief and save the reports under `proofs/<id>/check_results/`.
2. `generate_data.py` parses the `autoground.correspondence` claims and walks `certify` supports to derive every requirement's category, note, `bridgeCatalog`, `outOfScope` list, and real oracle confidence/probability numbers directly into `data.json`.
3. `ui/app.js` renders the derived categories and `data.bridgeCatalog` without needing hardcoded verdict tables.

## Structure

- `index.html`, `ui/` — Static paper-first explorer (zero build step, KaTeX typesetting). The official paper sits on the left with extracted claim overlays; the Lean formalization sits on the right and stays linked to the selected claim.
- `proofs/manifest.json` — Registry of proofs loaded by the explorer.
- `proofs/<id>/` — Self-contained proof directory containing `.brief` certificates, ground-truth witnesses, Lean/Mathlib sources, generated `data.json`, an HTML rendering of the official paper (`paper.html`), and hardcoded claim-region mappings (`paper_regions.json`) in a format that Jev box-question output can replace later.

## Preview Locally

```bash
python3 -m http.server 8000
```

Then open `http://localhost:8000`.

## Adding a Proof

1. Create `proofs/<id>/` with its `.brief` certificates, witnesses, and generated `data.json`.
2. Add an entry for `<id>` to `proofs/manifest.json`.
