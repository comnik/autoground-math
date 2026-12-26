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
