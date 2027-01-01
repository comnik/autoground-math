#!/usr/bin/env python3
"""Write <id>/index.html for every proof in proofs/manifest.json.

Each page is a tiny stub that loads the shared explorer in ui/. Re-run this
script after adding a proof, or copy an existing <id>/index.html and change
data-proof-id.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "proofs" / "manifest.json"
TEMPLATE = ROOT / "ui" / "explorer.html"


def fail(msg: str) -> None:
    print(f"ERROR: {msg}", file=sys.stderr)
    raise SystemExit(1)


def render_page(proof_id: str, title: str) -> str:
    template = TEMPLATE.read_text(encoding="utf-8")
    if "{{PROOF_ID}}" not in template or "{{TITLE}}" not in template:
        fail("ui/explorer.html is missing {{PROOF_ID}} or {{TITLE}} placeholders")
    return template.replace("{{PROOF_ID}}", proof_id).replace("{{TITLE}}", title)


def load_proofs() -> list[dict]:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    proofs = manifest.get("proofs") or []
    if not proofs:
        fail("proofs/manifest.json has no proofs")
    return proofs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Fail if any generated entry page is missing or stale",
    )
    args = parser.parse_args()

    stale = []
    for entry in load_proofs():
        proof_id = entry.get("id")
        if not proof_id:
            fail("manifest entry is missing id")
        title = entry.get("shortTitle") or entry.get("title") or proof_id
        dest = ROOT / proof_id / "index.html"
        rendered = render_page(proof_id, title)
        if args.check:
            if not dest.is_file():
                stale.append(f"missing {dest.relative_to(ROOT)}")
            elif dest.read_text(encoding="utf-8") != rendered:
                stale.append(f"stale {dest.relative_to(ROOT)}")
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(rendered, encoding="utf-8")
        print(f"wrote {dest.relative_to(ROOT)}")

    if stale:
        fail("entry pages out of date; run python3 scripts/sync_proof_pages.py\n  " + "\n  ".join(stale))
    if args.check:
        print("proof entry pages are in sync")


if __name__ == "__main__":
    main()
