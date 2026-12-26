# Birch and Swinnerton-Dyer Conjecture — Formalization Grounding Contract

Static GitHub Pages site presenting the two-sided [`autoground`](https://github.com/typesafe-ai/autoground) verification certificate linking:

- **Official Ground Truth:** Andrew Wiles's Clay Mathematics Institute Millennium Prize Problem statement (`ground_truth/birchswin.pdf`, pp. 1–2)
- **Lean 4 Formalization:** OpenAI's `WeierstrassCurve.Affine.Rat.weakBSD` (`lean/BSD.lean`, `lean/BSD.json`) over pinned upstream Mathlib (`d13f23b7`, `lean/mathlib/*.lean`)

through a blind, artifact-agnostic 24-clause mathematical contract (`contract.brief`).

Clicking any requirement on the interactive page unfolds both sides of the argument side-by-side:
- **Official Problem Statement → Contract** (`truth.brief`, 48/48 `✓`, 0 assumptions)
- **Lean 4 Formalization → Contract** (`lean_statement.brief` with `--assumptions waivers.brief`, 65/65 internal claims `✓`, 12/24 direct contract clauses incl. all 3 core BSD clauses `✓`, and 12 literal divergences / background theorems honestly flagged)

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
```
