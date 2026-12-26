# Birch and Swinnerton-Dyer Conjecture — Formalization Grounding Contract

Static GitHub Pages site presenting the two-sided [`autoground`](https://github.com/typesafe-ai/autoground) verification certificate linking:

- **Official Ground Truth:** Andrew Wiles's Clay Mathematics Institute Millennium Prize Problem statement (`ground_truth/birchswin.pdf`, pp. 1–2)
- **Lean 4 Formalization:** OpenAI's `WeierstrassCurve.Affine.Rat.weakBSD` (`lean/BSD.lean`, `lean/BSD.json`) over pinned upstream Mathlib (`d13f23b7`, `lean/mathlib/*.lean`)

through a blind, artifact-agnostic 24-clause mathematical contract (`contract.brief`).

The interactive page is a paper-first split view:
- **Left:** HTML rendering of Wiles's official statement, with the 24 extracted `truth.brief` claims overlaid on the sentences they come from. A scan view shows the same claims as boxes on the page images.
- **Right:** Lean 4 / Mathlib sources. Selecting a paper claim highlights the matching contract clause and the Lean declarations that formalize it; selecting a highlighted Lean declaration jumps back to the paper claim.

Region boxes are currently hardcoded in [`paper_regions.json`](paper_regions.json) (`autoground.paper-claim-regions.v3`). Each claim stores an `htmlAnchor` plus normalized page boxes `{page, x, y, w, h}` so later Jev box-question output can replace the boxes without changing the explorer. The same file separates each claim's `theorem` entry in `BSD.lean` from its Mathlib `definedBy` declarations, so the right-hand side can show those roles stacked instead of jumping to a single winner declaration. It also stores trust-boundary facts, reverse-audit clauses, Mathlib convention glosses, and bridge classes.

Validate the mappings with:

```bash
python3 scripts/validate_paper_regions.py
```

## Re-Verify Certificates & Regenerate Proof Data

Run from `proofs/bsd/`:

```bash
autoground check truth.brief --against contract.brief --budget 50
autoground check lean_statement.brief --against contract.brief --assumptions waivers.brief --budget 100
autoground check correspondence.brief --budget 100
```

If any `.brief` file changes, regenerate `proofs/bsd/data.json` with:

```bash
python3 scripts/generate_data.py
python3 scripts/validate_paper_regions.py
```
