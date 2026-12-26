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


def main() -> None:
    regions = json.loads(REGIONS.read_text(encoding="utf-8"))
    paper = PAPER.read_text(encoding="utf-8")
    data = json.loads(DATA.read_text(encoding="utf-8"))

    if regions.get("format") != "autoground.paper-claim-regions.v1":
        fail("unexpected region format")

    truth_ids = set((data.get("truthNodes") or {}).keys())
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

    for claim in claims:
        cid = claim["id"]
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
        for key in claim.get("lean") or []:
            if key not in decls:
                fail(f"{cid}: unknown lean declaration {key}")

    mapped_reqs = {r["id"] for r in regions.get("requirements") or []}
    if mapped_reqs != req_ids:
        fail(f"requirement map mismatch: {sorted(mapped_reqs ^ req_ids)}")

    for req in regions.get("requirements") or []:
        for cid in req.get("claimIds") or []:
            if cid not in truth_ids:
                fail(f"{req['id']}: unknown claim {cid}")
        for key in req.get("lean") or []:
            if key not in decls:
                fail(f"{req['id']}: unknown lean declaration {key}")

    for key, decl in decls.items():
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
