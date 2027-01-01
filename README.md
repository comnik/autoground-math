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
| **Birch and Swinnerton-Dyer Conjecture** | Andrew Wiles, Clay Millennium Prize Problem (`proofs/bsd/ground_truth/birchswin.pdf`) | OpenAI `WeierstrassCurve.Affine.Rat.strongBSD` + Mathlib `d13f23b7` | [`/bsd/`](https://math.autoground.org/bsd/) |

## Correspondence Vocabulary Convention

Correspondence metadata lives in the briefs, not in generator scripts. Only **literal divergences** are checked claims, using the shared namespace in [`proofs/lib/autoground.correspondence.brief`](proofs/lib/autoground.correspondence.brief). Bridge kinds, the direct/bridge choice, and out-of-scope notes are carried by **identifier names**, which the oracle never evaluates. Unused `term` declarations are accepted by `autoground check` and cost no oracle calls.

```brief
(ns my.proof.lean
  (:require [my.proof.contract :refer :all]
            [autoground.correspondence :as corr]))
```

### Naming rules

| Metadata | Rule | Example |
| --- | --- | --- |
| **Bridge kind** | Every waiver assumption sense named `bridge_...` must be `bridge_<kind>_<name>`, where `<kind>` is `definition`, `classical`, or `analytic`. The bridge text shown in the UI is the assumption's own sentence. | `(sense bridge_classical_mordell_background "...")` |
| **Direct match** | One unused term per requirement: `(term via_direct_<requirement> "<note>")`. | `(term via_direct_rank_definition "...")` |
| **Bridge-backed** | One unused term per requirement: `(term via_bridge_<requirement> "<note>")`. The note becomes the requirement's note in the explorer. Because the choice is declared, it does not change when a waiver is wrapped in an intermediate lemma. | `(term via_bridge_mordell_finitely_generated "...")` |
| **Literal divergence** | A checked claim: `(claim (corr/diverges req_<requirement> "<reason>") <support>)`. | see `proofs/bsd/lean_statement.brief` |
| **Out of scope** | One unused term per item: `(term oos_<item> "<note>")`. The term's text is the note. | `(term oos_remark2_generalizations "...")` |

Each contract requirement must have exactly one category: a `corr/diverges` claim, a `via_direct_` term, or a `via_bridge_` term.

### Loud failures

`generate_data.py` exits with status 2 and lists every problem when it finds:

- a `bridge_` identifier without a known kind,
- a malformed reserved term such as `via_brige_...`,
- a `via_`, `req_`, or `corr/diverges` reference to a requirement that does not exist,
- a requirement with no category marker, or with both a divergence claim and a `via_` marker,
- a leftover `corr/out_of_scope` or `corr/*_bridge` claim from the earlier prototype.

### How the explorer consumes it

1. Run `autoground check ... --json` for each brief and save the reports under `proofs/<id>/check_results/`.
2. `generate_data.py` reads the `corr/diverges` claims, the `via_` and `oos_` terms, and the `bridge_<kind>_` names, then writes each requirement's category and note, `bridgeCatalog`, `outOfScope`, and the oracle numbers from the `--json` reports into `data.json`.
3. `ui/app.js` colors claims from those derived categories: sage for direct matches, amber for divergences, slate-blue for bridge-backed requirements.

## Structure

- `index.html`, `ui/index.js` — Certificate catalog at `/`. Lists every proof in `proofs/manifest.json` and links to `/<id>/`.
- `<id>/index.html` — Tiny static entry page for one proof. It loads the shared explorer in `ui/` with `data-proof-id="<id>"`. GitHub Pages serves both `/<id>/` and `/<id>`.
- `ui/explorer.html`, `ui/app.js`, `ui/styles.css` — Shared paper-first explorer (zero build step, KaTeX typesetting). The official paper sits on the left with extracted claim overlays; the Lean formalization sits on the right and stays linked to the selected claim. The header reports the certificate verdict from `data.json` and the saved `autoground check` reports. A swap control puts Lean on the left for reverse navigation.
- `proofs/manifest.json` — Registry of proofs loaded by the catalog and the explorer.
- `proofs/<id>/` — Self-contained proof directory containing `.brief` certificates, ground-truth witnesses, Lean/Mathlib sources, generated `data.json`, an HTML rendering of the official paper (`paper.html`), and hardcoded claim-region mappings (`paper_regions.json`) in a format that Jev box-question output can replace later.
- `scripts/sync_proof_pages.py` — Regenerates each `<id>/index.html` from `ui/explorer.html`.
- `scripts/validate_site.py` — Checks that every manifest entry has data files and an explorer page.

## Preview Locally

```bash
python3 -m http.server 8000
```

Then open `http://localhost:8000` for the catalog, or `http://localhost:8000/bsd/` for the BSD explorer.

## Adding a Proof

1. Create `proofs/<id>/` with its `.brief` certificates, witnesses, generated `data.json`, `paper.html`, and `paper_regions.json`.
2. Add an entry for `<id>` to `proofs/manifest.json` with `id`, `title`, `subtitle`, `informalGroundTruth`, `formalization`, `dataPath`, and `basePath`. Optional heading fields: `statementHeading`, `formalizationUrl`, and `upstreamLabel`.
3. Write the explorer stub:
   ```bash
   python3 scripts/sync_proof_pages.py
   ```
   This creates `<id>/index.html` from `ui/explorer.html`. You can also copy `bsd/index.html` and change `data-proof-id` and the document title.
4. Check the registry:
   ```bash
   python3 scripts/validate_site.py
   python3 scripts/sync_proof_pages.py --check
   ```
5. Preview `http://localhost:8000/<id>/`.
