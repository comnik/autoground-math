#!/usr/bin/env python3
"""Check that every manifest proof has data files and a /<id>/ explorer page."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "proofs" / "manifest.json"


def fail(msg: str) -> None:
    print(f"ERROR: {msg}", file=sys.stderr)
    raise SystemExit(1)


def main() -> None:
    if not MANIFEST.is_file():
        fail("missing proofs/manifest.json")
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    proofs = manifest.get("proofs") or []
    if not proofs:
        fail("proofs/manifest.json has no proofs")

    index = (ROOT / "index.html").read_text(encoding="utf-8")
    if "certificate-list" not in index or "ui/index.js" not in index:
        fail("root index.html is not the certificate catalog")
    if 'id="paper-html-root"' in index:
        fail("root index.html still contains the proof explorer")

    seen = set()
    for entry in proofs:
        proof_id = entry.get("id")
        if not proof_id:
            fail("manifest entry is missing id")
        if proof_id in seen:
            fail(f"duplicate proof id {proof_id}")
        seen.add(proof_id)

        data_path = ROOT / entry.get("dataPath", "")
        base_path = ROOT / entry.get("basePath", "")
        if not data_path.is_file():
            fail(f"{proof_id}: missing {entry.get('dataPath')}")
        if not (base_path / "paper.html").is_file():
            fail(f"{proof_id}: missing {entry.get('basePath')}/paper.html")
        if not (base_path / "paper_regions.json").is_file():
            fail(f"{proof_id}: missing {entry.get('basePath')}/paper_regions.json")

        page = ROOT / proof_id / "index.html"
        if not page.is_file():
            fail(f"{proof_id}: missing {proof_id}/index.html")
        html = page.read_text(encoding="utf-8")
        if f'data-proof-id="{proof_id}"' not in html:
            fail(f"{proof_id}: entry page is missing data-proof-id")
        if 'src="../ui/app.js"' not in html:
            fail(f"{proof_id}: entry page does not load ../ui/app.js")
        if 'href="../ui/styles.css"' not in html:
            fail(f"{proof_id}: entry page does not load ../ui/styles.css")

    print(f"validated {len(proofs)} certificate entry page(s)")


if __name__ == "__main__":
    main()
