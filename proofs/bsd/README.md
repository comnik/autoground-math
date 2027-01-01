# Birch and Swinnerton-Dyer Conjecture (Full BSD) — Formalization Grounding Contract

Static GitHub Pages site presenting the two-sided [`autoground`](https://github.com/typesafe-ai/autoground) verification certificate linking:

- **Official Ground Truth:** Andrew Wiles's Clay Mathematics Institute Millennium Prize Problem statement (`ground_truth/birchswin.pdf`, pp. 1–2, including Remark 1's refined leading-coefficient formula)
- **Lean 4 Formalization:** OpenAI's `WeierstrassCurve.Affine.Rat.strongBSD` (`lean/BSD.lean` and `lean/BSD.json`, from `openai/math` commit `0364b3e0` `ComparatorChallenges/FCStrongBSD.{lean,json}`) over pinned upstream Mathlib (`d13f23b7`, `lean/mathlib/*.lean`)

through a blind, artifact-agnostic 32-clause mathematical contract (`contract.brief`, covering both weak BSD and Remark 1's full/strong BSD).

The interactive page is a paper-first split view:
- **Left:** HTML rendering of Wiles's official statement, with the 32 extracted `truth.brief` claims (24 base clauses + 8 Remark 1 full-BSD clauses) overlaid on the sentences they come from.
- **Right:** Lean 4 / Mathlib sources. Selecting a paper claim highlights the matching contract clause and the Lean declarations that formalize it; selecting a highlighted Lean declaration jumps back to the paper claim. The swap control puts Lean on the left so declarations and reverse-audit clauses can drive the paper.

Region boxes are stored in [`paper_regions.json`](paper_regions.json) (`autoground.paper-claim-regions.v3`). Validate the mappings with:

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
