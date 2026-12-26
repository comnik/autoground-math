/* ==========================================================================
   autoground math — Generic Proof Grounding Explorer
   Left: Proof Selector & Contract Requirements
   Right: Bidirectional Proof Tree (Ground Truth -> Requirement <- Formalization)
   ========================================================================== */

(function () {
  "use strict";

  const MANIFEST_URL = "proofs/manifest.json";

  const state = {
    manifest: null,
    proofEntry: null,
    data: null,
    cache: new Map(),
    reqById: new Map(),
    secById: new Map(),
    filter: "all",
    selectedId: null,
  };

  // DOM refs
  const proofSelect = document.getElementById("proof-select");
  const pageTitle = document.getElementById("page-title");
  const pageLede = document.getElementById("page-lede");
  const filterBar = document.getElementById("filter-bar");
  const contractRoot = document.getElementById("contract-root");
  const colophonEl = document.getElementById("colophon");
  const proofPane = document.getElementById("proof-pane");
  const proofCanvas = document.getElementById("proof-canvas");

  // Modal refs
  const modal = document.getElementById("witness-modal");
  const modalTitle = document.getElementById("modal-title");
  const modalBody = document.getElementById("modal-body");
  const modalRawLink = document.getElementById("modal-raw-link");
  const modalZoomBtn = document.getElementById("modal-zoom-btn");
  const modalCopyBtn = document.getElementById("modal-copy-btn");
  let currentModalSourceText = "";

  // ------------------------------------------------------------------------
  // Metadata Defaults & Path Helpers
  // ------------------------------------------------------------------------

  function getMeta() {
    const m = (state.data && state.data.meta) || {};
    return {
      id: m.id || (state.proofEntry && state.proofEntry.id) || "",
      title: m.title || (state.proofEntry && state.proofEntry.title) || "Formalization Grounding Contract",
      documentTitle: m.documentTitle || `${m.title || "Proof"} — autoground math`,
      ledeHtml: m.ledeHtml || "",
      verdictHtml: m.verdictHtml || "",
      contractFile: m.contractFile || "contract.brief",
      truthSide: {
        label: "Official Statement → Contract",
        shortLabel: "Official statement",
        nodeKindLabel: "Ground Truth",
        briefFile: "truth.brief",
        ...(m.truthSide || {}),
      },
      formalSide: {
        label: "Formalization → Contract",
        shortLabel: "Formalization",
        leafKindLabel: "Formal Leaf",
        lemmaKindLabel: "Intermediate Lemma",
        bridgeKindLabel: "Classical Bridge",
        briefFile: "lean_statement.brief",
        waiversFile: "waivers.brief",
        waiversLabel: "Assumed bridges",
        ...(m.formalSide || {}),
      },
      auditLabel: m.auditLabel || "Reverse audit & drift tests",
      filesLabel: m.filesLabel || "Witness files & CLI commands",
      pathPrefixes: Array.isArray(m.pathPrefixes)
        ? m.pathPrefixes
        : [
            ["ground_truth/", ""],
            ["lean/mathlib/", "mathlib/"],
          ],
    };
  }

  function resolveAssetPath(relPath) {
    if (!relPath) return "";
    if (/^(https?:)?\/\//i.test(relPath) || relPath.startsWith("/")) return relPath;
    const base = (state.proofEntry && state.proofEntry.basePath) || "";
    if (!base) return relPath;
    return `${base.replace(/\/+$/, "")}/${relPath.replace(/^\/+/, "")}`;
  }

  function shortPath(p) {
    let out = String(p || "");
    const { pathPrefixes } = getMeta();
    for (const [prefix, replacement] of pathPrefixes) {
      if (out.startsWith(prefix)) {
        out = replacement + out.slice(prefix.length);
        break;
      }
    }
    return out;
  }

  // ------------------------------------------------------------------------
  // Formatting & KaTeX Helpers
  // ------------------------------------------------------------------------

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function formatInlineProse(str) {
    if (!str) return "";
    return str
      .split(/(`[^`]+`)/g)
      .map((part) => {
        if (part.startsWith("`") && part.endsWith("`") && part.length >= 2) {
          return `<code>${escapeHtml(part.slice(1, -1))}</code>`;
        }
        return escapeHtml(part);
      })
      .join("");
  }

  function typesetMath(el) {
    if (!el || typeof window.renderMathInElement !== "function") return;
    window.renderMathInElement(el, {
      delimiters: [
        { left: "$$", right: "$$", display: true },
        { left: "$", right: "$", display: false },
        { left: "\\(", right: "\\)", display: false },
        { left: "\\[", right: "\\]", display: true },
      ],
      throwOnError: false,
      ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code"],
    });
  }

  function categoryLabel(cat) {
    switch (cat) {
      case "certified":
        return "certified";
      case "divergence":
        return "literal divergence";
      case "background":
        return "unstated background";
      case "scope":
        return "scope nuance";
      default:
        return cat || "flagged";
    }
  }

  function computeFormalDepth(refs, visited = new Set()) {
    const nodes = (state.data && state.data.leanNodes) || {};
    let maxD = 0;
    for (const id of refs || []) {
      if (visited.has(id)) continue;
      const nextVis = new Set(visited);
      nextVis.add(id);
      const node = nodes[id];
      if (node && node.kind === "lemma" && node.support && node.support.refs) {
        maxD = Math.max(maxD, 1 + computeFormalDepth(node.support.refs, nextVis));
      } else {
        maxD = Math.max(maxD, 1);
      }
    }
    return maxD;
  }

  function buildRawSnippet(req, side) {
    const meta = getMeta();
    const DATA = state.data;
    if (side === "truth") {
      const out = [
        `;; ${meta.contractFile} (L${req.contractLines[0]}–${req.contractLines[1]})`,
        req.rawContract,
        "",
        `;; ${meta.truthSide.briefFile} (L${req.truth.lines[0]}–${req.truth.lines[1]})`,
        req.truth.rawCertify,
      ];
      for (const rid of req.truth.refs) {
        const n = DATA.truthNodes[rid];
        if (n) out.push("", n.rawSense, n.rawClaim || "");
      }
      return out.join("\n");
    }

    const out = [
      `;; ${meta.contractFile} (L${req.contractLines[0]}–${req.contractLines[1]})`,
      req.rawContract,
      "",
      `;; ${meta.formalSide.briefFile} (L${req.lean.lines[0]}–${req.lean.lines[1]})`,
      req.lean.rawCertify,
    ];
    for (const rid of req.lean.refs) {
      const n = DATA.leanNodes[rid];
      if (n) {
        out.push("", n.rawSense);
        if (n.rawClaim) out.push(n.rawClaim);
        else if (n.kind === "assume") out.push(`(assume (${n.id}))`);
      }
    }
    return out.join("\n");
  }

  // ------------------------------------------------------------------------
  // URL State Helpers (?proof=<id>#<reqId>)
  // ------------------------------------------------------------------------

  function updateUrl(proofId, reqId, push = false) {
    try {
      const url = new URL(window.location.href);
      const isDefault = state.manifest && proofId === state.manifest.defaultProof;
      if (isDefault) {
        url.searchParams.delete("proof");
      } else {
        url.searchParams.set("proof", proofId);
      }
      url.hash = reqId ? `#${encodeURIComponent(reqId)}` : "";
      if (push) {
        history.pushState(null, "", url.toString());
      } else {
        history.replaceState(null, "", url.toString());
      }
    } catch (_e) {}
  }

  function getUrlProofId() {
    const params = new URLSearchParams(window.location.search);
    return params.get("proof");
  }

  function getUrlReqId() {
    const raw = window.location.hash.replace(/^#/, "");
    return raw ? decodeURIComponent(raw) : "";
  }

  // ------------------------------------------------------------------------
  // Bidirectional Proof Tree Rendering
  // ------------------------------------------------------------------------

  function renderTruthLeafCard(node) {
    const meta = getMeta();
    const card = document.createElement("div");
    card.className = "tnode";

    const witnesses = ((node.support && node.support.paths) || [])
      .map((p) => {
        const isImg = /\.(png|jpe?g|webp|gif|svg)$/i.test(p);
        return `<button type="button" class="witness-link" data-witness="${escapeHtml(p)}" data-witness-type="${isImg ? "image" : "code"}">${escapeHtml(shortPath(p))}</button>`;
      })
      .join(" ");

    card.innerHTML = `
      <div class="tnode-head">
        <span class="tnode-kind">${escapeHtml(meta.truthSide.nodeKindLabel)} · ✓</span>
        <span class="tnode-id">${escapeHtml(node.id)}</span>
      </div>
      <div class="tnode-prose">${node.html}</div>
      <div class="tnode-foot">
        <span>${witnesses}</span>
      </div>
    `;
    return card;
  }

  function renderFormalSubtree(refId, depth, defaultOpenDepth, allowHorizontal, ancestors) {
    const DATA = state.data;
    const meta = getMeta();

    // Cross-reference to another certified contract requirement
    if (!DATA.leanNodes[refId] && state.reqById.has(refId)) {
      const target = state.reqById.get(refId);
      const box = document.createElement("div");
      box.className = "tnode tnode--reqref";
      box.innerHTML = `
        <div class="tnode-head">
          <span class="tnode-kind">Certified Requirement · §${escapeHtml(target.number)}</span>
          <span class="tnode-id">${escapeHtml(refId)}</span>
        </div>
        <div class="tnode-prose">${escapeHtml(target.latex || target.text)}</div>
        <div class="tnode-foot">
          <button type="button" class="witness-link" data-select-req="${escapeHtml(refId)}">Open ${escapeHtml(target.number)} →</button>
        </div>
      `;
      return { el: box, toggles: [] };
    }

    const node = DATA.leanNodes[refId];
    if (!node) {
      const fallback = document.createElement("div");
      fallback.className = "tnode";
      fallback.textContent = refId;
      return { el: fallback, toggles: [] };
    }

    const isBridge = node.kind === "assume";
    const isLemma = node.kind === "lemma";
    const isLeaf = node.kind === "leaf";

    const wrap = document.createElement("div");
    wrap.style.width = "100%";
    wrap.style.display = "flex";
    wrap.style.flexDirection = "column";
    wrap.style.alignItems = "center";

    const card = document.createElement("div");
    card.className = `tnode${isBridge ? " tnode--bridge" : isLemma ? " tnode--lemma" : ""}`;

    const kindLabel = isBridge
      ? `${meta.formalSide.bridgeKindLabel} · assume`
      : isLemma
      ? `${meta.formalSide.lemmaKindLabel} · ✓`
      : `${meta.formalSide.leafKindLabel} · ✓`;

    let footLeft = "";
    if (isLeaf && node.support && node.support.paths) {
      footLeft = node.support.paths
        .map((p) => {
          const isImg = /\.(png|jpe?g|webp|gif|svg)$/i.test(p);
          return `<button type="button" class="witness-link" data-witness="${escapeHtml(p)}" data-witness-type="${isImg ? "image" : "code"}">${escapeHtml(shortPath(p))}</button>`;
        })
        .join(" ");
    } else if (isBridge && meta.formalSide.waiversFile) {
      footLeft = `<button type="button" class="witness-link" data-witness="${escapeHtml(meta.formalSide.waiversFile)}" data-witness-type="code">${escapeHtml(meta.formalSide.waiversFile)}</button>`;
    }

    card.innerHTML = `
      <div class="tnode-head">
        <span class="tnode-kind">${escapeHtml(kindLabel)}</span>
        <span class="tnode-id">${escapeHtml(node.id)}</span>
      </div>
      <div class="tnode-prose">${node.html}</div>
    `;

    const foot = document.createElement("div");
    foot.className = "tnode-foot";
    if (footLeft) {
      const span = document.createElement("span");
      span.innerHTML = footLeft;
      foot.appendChild(span);
    }

    const toggles = [];

    if (isLemma && node.support && node.support.refs && node.support.refs.length > 0) {
      const childRefs = node.support.refs.filter((cid) => !ancestors.has(cid));
      if (childRefs.length > 0) {
        const initiallyOpen = depth < defaultOpenDepth;
        const toggleBtn = document.createElement("button");
        toggleBtn.type = "button";
        toggleBtn.className = "branch-toggle";
        toggleBtn.textContent = initiallyOpen
          ? `− ${childRefs.length} ${childRefs.length === 1 ? "premise" : "premises"}`
          : `+ ${childRefs.length} ${childRefs.length === 1 ? "premise" : "premises"}`;
        foot.appendChild(toggleBtn);

        const childrenWrap = document.createElement("div");
        childrenWrap.className = "children-wrap";
        childrenWrap.style.width = "100%";
        childrenWrap.style.display = "flex";
        childrenWrap.style.flexDirection = "column";
        childrenWrap.style.alignItems = "center";
        childrenWrap.hidden = !initiallyOpen;

        let built = false;
        const childToggles = [];

        const buildChildren = () => {
          if (built) return;
          built = true;

          const nextAnc = new Set(ancestors);
          nextAnc.add(refId);

          const useHorizontal = allowHorizontal && depth <= 1 && childRefs.length <= 3;

          if (useHorizontal) {
            const substem = document.createElement("div");
            substem.className = "branch-substem";
            childrenWrap.appendChild(substem);

            const row = document.createElement("ul");
            row.className = "down-row";
            for (const cid of childRefs) {
              const li = document.createElement("li");
              li.className = `down-branch${childRefs.length === 1 ? " down-branch--wide" : ""}`;
              const sub = renderFormalSubtree(cid, depth + 1, defaultOpenDepth, childRefs.length === 1, nextAnc);
              li.appendChild(sub.el);
              childToggles.push(...sub.toggles);
              row.appendChild(li);
            }
            childrenWrap.appendChild(row);
          } else {
            const vlist = document.createElement("ul");
            vlist.className = "vbranch";
            for (const cid of childRefs) {
              const li = document.createElement("li");
              li.className = "vbranch-item";
              const sub = renderFormalSubtree(cid, depth + 1, defaultOpenDepth, false, nextAnc);
              li.appendChild(sub.el);
              childToggles.push(...sub.toggles);
              vlist.appendChild(li);
            }
            childrenWrap.appendChild(vlist);
          }

          typesetMath(childrenWrap);
        };

        if (initiallyOpen) {
          buildChildren();
        }

        const setOpen = (open, recursive = false) => {
          if (open) buildChildren();
          childrenWrap.hidden = !open;
          toggleBtn.textContent = open
            ? `− ${childRefs.length} ${childRefs.length === 1 ? "premise" : "premises"}`
            : `+ ${childRefs.length} ${childRefs.length === 1 ? "premise" : "premises"}`;
          if (recursive) {
            for (const ct of childToggles) ct(open, true);
          }
        };

        toggleBtn.addEventListener("click", () => {
          setOpen(childrenWrap.hidden, false);
        });

        toggles.push(setOpen);

        card.appendChild(foot);
        wrap.appendChild(card);
        wrap.appendChild(childrenWrap);
        return { el: wrap, toggles };
      }
    }

    if (foot.childNodes.length > 0) {
      card.appendChild(foot);
    }
    wrap.appendChild(card);
    return { el: wrap, toggles };
  }

  function renderProofView(req) {
    const DATA = state.data;
    const meta = getMeta();
    proofCanvas.innerHTML = "";
    const sec = state.secById.get(req.sectionId);
    const isCert = req.lean.category === "certified";
    const leanDepth = computeFormalDepth(req.lean.refs);
    const defaultOpenDepth = leanDepth <= 3 ? 3 : 2;

    // ======================================================================
    // 1. TOP HALF: Upward Proof Tree (Ground Truth -> Contract)
    // ======================================================================
    const upZone = document.createElement("section");
    upZone.className = "tree-zone tree-zone--up";
    upZone.setAttribute("aria-label", meta.truthSide.label);

    const truthNodes = (req.truth.refs || []).map((id) => DATA.truthNodes[id]).filter(Boolean);
    const upRow = document.createElement("ul");
    upRow.className = truthNodes.length > 3 ? "up-row up-row--grid" : "up-row";

    for (const tnode of truthNodes) {
      const li = document.createElement("li");
      li.className = "up-branch";
      li.appendChild(renderTruthLeafCard(tnode));
      upRow.appendChild(li);
    }
    upZone.appendChild(upRow);

    const upRaw = document.createElement("pre");
    upRaw.className = "proof-raw";
    upRaw.hidden = true;
    upRaw.textContent = buildRawSnippet(req, "truth");

    const truthAssumptions = req.truth.assumptionCount || 0;
    const truthStatusText = `${meta.truthSide.briefFile} · ✓ ${req.truth.status || "certified"} · ${truthAssumptions} ${truthAssumptions === 1 ? "assumption" : "assumptions"}`;

    const upStem = document.createElement("div");
    upStem.className = "direction-stem";
    upStem.innerHTML = `
      <div class="stem-line stem-line--short"></div>
      <div class="direction-bar">
        <span class="dir-label">${escapeHtml(meta.truthSide.label)}</span>
        <span class="dir-status">${escapeHtml(truthStatusText)}</span>
        <button type="button" class="dir-action" data-raw-btn="truth">raw</button>
      </div>
      <div class="stem-line stem-line--short"></div>
      <span class="stem-arrow" aria-hidden="true">↓</span>
    `;
    upZone.appendChild(upStem);
    upZone.appendChild(upRaw);
    proofCanvas.appendChild(upZone);

    upStem.querySelector('[data-raw-btn="truth"]').addEventListener("click", (e) => {
      upRaw.hidden = !upRaw.hidden;
      e.currentTarget.classList.toggle("is-active", !upRaw.hidden);
    });

    // ======================================================================
    // 2. CENTER FULCRUM: Selected Contract Requirement
    // ======================================================================
    const fulcrum = document.createElement("section");
    fulcrum.className = "req-fulcrum";
    fulcrum.setAttribute("aria-label", "Selected contract requirement");
    fulcrum.innerHTML = `
      <div class="fulcrum-kicker">
        <span class="fulcrum-num">§${sec ? escapeHtml(sec.numeral) : ""} · ${escapeHtml(req.number)}</span>
        <span>${escapeHtml(req.id)}</span>
      </div>
      <p class="fulcrum-statement">${escapeHtml(req.latex || req.text)}</p>
    `;
    proofCanvas.appendChild(fulcrum);

    // ======================================================================
    // 3. BOTTOM HALF: Downward Proof Tree (Formalization -> Contract)
    // ======================================================================
    const downZone = document.createElement("section");
    downZone.className = "tree-zone tree-zone--down";
    downZone.setAttribute("aria-label", meta.formalSide.label);

    const downRaw = document.createElement("pre");
    downRaw.className = "proof-raw";
    downRaw.hidden = true;
    downRaw.textContent = buildRawSnippet(req, "lean");

    const hasExpandable = leanDepth > 2;
    const downStem = document.createElement("div");
    downStem.className = "direction-stem";
    downStem.innerHTML = `
      <span class="stem-arrow" aria-hidden="true">↑</span>
      <div class="stem-line stem-line--short"></div>
      <div class="direction-bar">
        <span class="dir-label">${escapeHtml(meta.formalSide.label)}</span>
        <span class="dir-status${isCert ? "" : " dir-status--flagged"}">
          ${escapeHtml(meta.formalSide.briefFile)} · ${isCert ? "✓ certified" : `? ${escapeHtml(categoryLabel(req.lean.category))}`}
          ${req.lean.assumptionCount > 0 ? `· ${req.lean.assumptionCount} ${req.lean.assumptionCount === 1 ? "bridge" : "bridges"}` : ""}
        </span>
        ${hasExpandable ? `<button type="button" class="dir-action" data-expand-all-tree>expand all</button>` : ""}
        <button type="button" class="dir-action" data-raw-btn="lean">raw</button>
      </div>
    `;
    downZone.appendChild(downStem);
    downZone.appendChild(downRaw);

    if (req.lean.note) {
      const note = document.createElement("div");
      note.className = "flagged-note";
      const o = req.lean.oracle;
      const oracleLine = o
        ? `<div class="flagged-oracle">autoground oracle: entailed ${o.e.toFixed(2)} · contradicted ${o.c.toFixed(2)} · neutral ${o.n.toFixed(2)} (conf ${o.conf.toFixed(2)})</div>`
        : "";
      note.innerHTML = `
        <div class="flagged-note-head">${escapeHtml(categoryLabel(req.lean.category))}</div>
        <div>${formatInlineProse(req.lean.note)}</div>
        ${oracleLine}
      `;
      downZone.appendChild(note);
    }

    const rootDrop = document.createElement("div");
    rootDrop.className = "stem-line stem-line--short";
    downZone.appendChild(rootDrop);

    const rootToggles = [];
    const rootRefs = req.lean.refs || [];

    const downRow = document.createElement("ul");
    downRow.className = "down-row";
    for (const rid of rootRefs) {
      const li = document.createElement("li");
      li.className = `down-branch${rootRefs.length === 1 ? " down-branch--wide" : ""}`;
      const sub = renderFormalSubtree(
        rid,
        1,
        defaultOpenDepth,
        rootRefs.length <= 2,
        new Set([req.id])
      );
      li.appendChild(sub.el);
      rootToggles.push(...sub.toggles);
      downRow.appendChild(li);
    }
    downZone.appendChild(downRow);
    proofCanvas.appendChild(downZone);

    downStem.querySelector('[data-raw-btn="lean"]').addEventListener("click", (e) => {
      downRaw.hidden = !downRaw.hidden;
      e.currentTarget.classList.toggle("is-active", !downRaw.hidden);
    });

    const expandAllBtn = downStem.querySelector("[data-expand-all-tree]");
    if (expandAllBtn) {
      let allExpanded = false;
      expandAllBtn.addEventListener("click", () => {
        allExpanded = !allExpanded;
        for (const fn of rootToggles) fn(allExpanded, true);
        expandAllBtn.textContent = allExpanded ? "collapse tree" : "expand all";
        expandAllBtn.classList.toggle("is-active", allExpanded);
      });
    }

    typesetMath(proofCanvas);
    proofPane.scrollTo({ top: 0, behavior: "smooth" });
  }

  // ------------------------------------------------------------------------
  // Left Column: Dynamic Filters, Contract List & Selection
  // ------------------------------------------------------------------------

  function renderFilterBar() {
    let total = 0;
    let certified = 0;
    let divergence = 0;
    let notes = 0;

    for (const sec of state.data.sections) {
      for (const r of sec.requirements) {
        total += 1;
        const cat = r.lean && r.lean.category;
        if (cat === "certified") certified += 1;
        else if (cat === "divergence") divergence += 1;
        else notes += 1;
      }
    }

    const tabs = [{ key: "all", label: `All (${total})` }];
    if (certified > 0 && certified < total) tabs.push({ key: "certified", label: `Certified (${certified})` });
    if (divergence > 0) tabs.push({ key: "divergence", label: `Divergences (${divergence})` });
    if (notes > 0) tabs.push({ key: "notes", label: `Other (${notes})` });

    filterBar.innerHTML = tabs
      .map((t, idx) => {
        const sep = idx > 0 ? `<span class="sep" aria-hidden="true">·</span>` : "";
        const active = state.filter === t.key ? " is-active" : "";
        return `${sep}<button type="button" class="filter-link${active}" data-filter="${t.key}">${escapeHtml(t.label)}</button>`;
      })
      .join("");
  }

  function matchesFilter(req) {
    if (state.filter === "all") return true;
    const cat = req.lean && req.lean.category;
    if (state.filter === "notes") {
      return cat !== "certified" && cat !== "divergence";
    }
    return cat === state.filter;
  }

  function visibleReqIds() {
    const ids = [];
    for (const sec of state.data.sections) {
      for (const r of sec.requirements) {
        if (matchesFilter(r)) ids.push(r.id);
      }
    }
    return ids;
  }

  function selectRequirement(reqId, opts = {}) {
    if (!state.reqById.has(reqId)) return;
    const req = state.reqById.get(reqId);

    if (!matchesFilter(req)) {
      state.filter = "all";
      filterBar.querySelectorAll(".filter-link").forEach((b) => {
        b.classList.toggle("is-active", b.dataset.filter === "all");
      });
      renderContractList();
    }

    state.selectedId = reqId;
    contractRoot.querySelectorAll(".req-row").forEach((row) => {
      const active = row.dataset.reqId === reqId;
      row.classList.toggle("is-selected", active);
      row.setAttribute("aria-current", active ? "true" : "false");
    });

    if (opts.scrollList) {
      const row = contractRoot.querySelector(`.req-row[data-req-id="${CSS.escape(reqId)}"]`);
      if (row) row.scrollIntoView({ behavior: "smooth", block: "nearest" });
    }

    renderProofView(req);

    if (!opts.skipUrl) {
      updateUrl(state.proofEntry.id, reqId, Boolean(opts.push));
    }
  }

  function renderContractList() {
    const meta = getMeta();
    contractRoot.innerHTML = "";

    for (const sec of state.data.sections) {
      const visibleReqs = sec.requirements.filter(matchesFilter);
      if (visibleReqs.length === 0) continue;

      const secEl = document.createElement("section");
      secEl.className = "contract-section";
      secEl.id = sec.id;
      secEl.innerHTML = `
        <div class="section-heading">
          <span class="section-numeral">§${escapeHtml(sec.numeral)}</span>
          <h2 class="section-title">${escapeHtml(sec.titleLatex || sec.title)}</h2>
        </div>
      `;

      const ul = document.createElement("ul");
      ul.className = "req-list";

      for (const req of visibleReqs) {
        const isCert = req.lean.category === "certified";
        const isSel = state.selectedId === req.id;
        const markTitle = isCert
          ? `${meta.truthSide.shortLabel} ✓ · ${meta.formalSide.shortLabel} ✓`
          : `${meta.truthSide.shortLabel} ✓ · ${meta.formalSide.shortLabel} ? (${categoryLabel(req.lean.category)})`;

        const li = document.createElement("li");
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = `req-row${isSel ? " is-selected" : ""}`;
        btn.dataset.reqId = req.id;
        btn.setAttribute("aria-current", isSel ? "true" : "false");
        btn.innerHTML = `
          <span class="req-num">${escapeHtml(req.number)}</span>
          <span class="req-text">${escapeHtml(req.latex || req.text)}</span>
          <span class="req-mark${isCert ? "" : " req-mark--flagged"}" title="${escapeHtml(markTitle)}">${isCert ? "✓" : "?"}</span>
        `;
        btn.addEventListener("click", () => selectRequirement(req.id));
        li.appendChild(btn);
        ul.appendChild(li);
      }

      secEl.appendChild(ul);
      contractRoot.appendChild(secEl);
    }

    typesetMath(contractRoot);
  }

  // ------------------------------------------------------------------------
  // Quiet Colophon Disclosures (Left Column Bottom)
  // ------------------------------------------------------------------------

  function renderColophon() {
    const DATA = state.data;
    const meta = getMeta();
    colophonEl.innerHTML = "";

    const hasVerdict = Boolean(meta.verdictHtml);
    const waivers = DATA.waivers || [];
    const audit = DATA.audit || {};
    const hasAudit =
      (audit.correspondence && audit.correspondence.highlights && audit.correspondence.highlights.length > 0) ||
      (audit.driftTests && audit.driftTests.length > 0);
    const hasFiles =
      (audit.commands && audit.commands.length > 0) ||
      (audit.files &&
        ((audit.files.briefs && audit.files.briefs.length > 0) ||
          (audit.files.groundTruth && audit.files.groundTruth.length > 0) ||
          (audit.files.lean && audit.files.lean.length > 0)));

    if (!hasVerdict && waivers.length === 0 && !hasAudit && !hasFiles) {
      return;
    }

    const dinkus = document.createElement("hr");
    dinkus.className = "dinkus";
    dinkus.setAttribute("aria-hidden", "true");
    colophonEl.appendChild(dinkus);

    if (hasVerdict) {
      const p = document.createElement("p");
      p.className = "colophon-summary";
      p.innerHTML = meta.verdictHtml;
      colophonEl.appendChild(p);
    }

    if (waivers.length > 0) {
      const details = document.createElement("details");
      details.className = "note-disclosure";
      const filePart = meta.formalSide.waiversFile
        ? ` (<code>${escapeHtml(meta.formalSide.waiversFile)}</code>, ${waivers.length})`
        : ` (${waivers.length})`;
      details.innerHTML = `
        <summary><span>${escapeHtml(meta.formalSide.waiversLabel)}${filePart}</span></summary>
        <div class="disclosure-body"></div>
      `;
      const body = details.querySelector(".disclosure-body");
      const ol = document.createElement("ol");
      ol.className = "waiver-ol";
      for (const w of waivers) {
        const li = document.createElement("li");
        const refsHtml =
          w.usedBy && w.usedBy.length > 0
            ? `<span class="waiver-refs">used by ${w.usedBy
                .map((rid) => {
                  const r = state.reqById.get(rid);
                  return `<button type="button" class="waiver-ref-btn" data-select-req="${escapeHtml(rid)}">${r ? escapeHtml(r.number) : escapeHtml(rid)}</button>`;
                })
                .join("")}</span>`
            : "";
        li.innerHTML = `${w.html}${refsHtml}`;
        ol.appendChild(li);
      }
      body.appendChild(ol);
      colophonEl.appendChild(details);
    }

    if (hasAudit) {
      const details = document.createElement("details");
      details.className = "note-disclosure";
      const corr = audit.correspondence || {};
      const corrMeta = corr.file
        ? ` (<code>${escapeHtml(corr.file)}</code>${corr.total ? `, ${corr.passed}/${corr.total}` : ""})`
        : "";
      const highlightsHtml = (corr.highlights || [])
        .map((h) => `<li><strong>${escapeHtml(h.title)}.</strong> ${formatInlineProse(h.body)}</li>`)
        .join("");
      const driftHtml = (audit.driftTests || [])
        .map((d) => {
          const isImg = /\.(png|jpe?g|webp)$/i.test(d.target);
          const res =
            d.leanStatement && d.leanStatement !== "n/a"
              ? `${d.correspondence}; lean ${d.leanStatement}`
              : d.correspondence;
          return `
            <li>
              <strong>${escapeHtml(d.id)}</strong>
              (<button type="button" class="witness-link" data-witness="${escapeHtml(d.target)}" data-witness-type="${isImg ? "image" : "code"}">${escapeHtml(shortPath(d.target))}</button>):
              ${formatInlineProse(d.mutation)} — <code>${escapeHtml(res)}</code>
            </li>
          `;
        })
        .join("");
      details.innerHTML = `
        <summary><span>${escapeHtml(meta.auditLabel)}${corrMeta}</span></summary>
        <div class="disclosure-body">
          ${highlightsHtml ? `<ul class="audit-points">${highlightsHtml}</ul>` : ""}
          ${driftHtml ? `<ul class="drift-list">${driftHtml}</ul>` : ""}
        </div>
      `;
      colophonEl.appendChild(details);
    }

    if (hasFiles) {
      const details = document.createElement("details");
      details.className = "note-disclosure";
      const f = audit.files || {};
      const allFiles = [
        ...(f.briefs || []).map((x) => ({ type: "code", ...x })),
        ...(f.groundTruth || []).map((x) => ({ type: "image", ...x })),
        ...(f.lean || []).map((x) => ({ type: "code", ...x })),
      ];
      const fileItems = allFiles
        .map((item) => {
          if (item.type === "pdf") {
            return `<li><a href="${escapeHtml(resolveAssetPath(item.path))}" target="_blank" rel="noopener">${escapeHtml(item.path)} ↗</a></li>`;
          }
          return `<li><button type="button" class="witness-link" data-witness="${escapeHtml(item.path)}" data-witness-type="${escapeHtml(item.type)}">${escapeHtml(item.path)}</button></li>`;
        })
        .join("");
      const cmdBlock =
        audit.commands && audit.commands.length > 0
          ? `<pre class="cmd-pre">${escapeHtml(audit.commands.join("\n"))}</pre>`
          : "";
      details.innerHTML = `
        <summary><span>${escapeHtml(meta.filesLabel)}</span></summary>
        <div class="disclosure-body">
          ${cmdBlock}
          ${fileItems ? `<ul class="file-index">${fileItems}</ul>` : ""}
        </div>
      `;
      colophonEl.appendChild(details);
    }

    typesetMath(colophonEl);
  }

  // ------------------------------------------------------------------------
  // Witness Inspector Modal
  // ------------------------------------------------------------------------

  async function openWitnessModal(relPath, type) {
    const resolvedUrl = resolveAssetPath(relPath);
    modalTitle.textContent = relPath;
    modalRawLink.href = resolvedUrl;
    currentModalSourceText = "";

    const isImg = type === "image" || /\.(png|jpe?g|webp|gif|svg)$/i.test(relPath);
    modalZoomBtn.hidden = !isImg;
    modalCopyBtn.hidden = isImg;

    if (isImg) {
      modalZoomBtn.textContent = "Zoom";
      modalBody.innerHTML = `
        <div class="modal-img-wrap">
          <img src="${escapeHtml(resolvedUrl)}" alt="${escapeHtml(relPath)}" class="modal-img" id="modal-preview-img" />
        </div>
      `;
      modal.showModal();
      return;
    }

    modalBody.innerHTML = `<p style="color:var(--color-text-muted);font-size:0.85rem;">Loading ${escapeHtml(relPath)}…</p>`;
    modal.showModal();

    try {
      const resp = await fetch(resolvedUrl);
      if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
      const text = await resp.text();
      currentModalSourceText = text;
      const lines = text.split(/\r?\n/);
      const htmlLines = lines
        .map(
          (line, idx) =>
            `<div class="code-line"><span class="code-ln">${idx + 1}</span><span class="code-src">${escapeHtml(line)}</span></div>`
        )
        .join("");
      modalBody.innerHTML = `<div class="modal-code-wrap">${htmlLines}</div>`;
    } catch (_err) {
      modalBody.innerHTML = `<p>Could not fetch <code>${escapeHtml(relPath)}</code> inline. Use <strong>Raw ↗</strong> above.</p>`;
    }
  }

  modalZoomBtn.addEventListener("click", () => {
    const img = document.getElementById("modal-preview-img");
    if (!img) return;
    const z = img.classList.toggle("is-zoomed");
    modalZoomBtn.textContent = z ? "Fit" : "Zoom";
  });

  modalCopyBtn.addEventListener("click", () => {
    if (!currentModalSourceText) return;
    navigator.clipboard.writeText(currentModalSourceText).then(() => {
      modalCopyBtn.textContent = "Copied";
      setTimeout(() => (modalCopyBtn.textContent = "Copy"), 1400);
    });
  });

  document.getElementById("modal-close").addEventListener("click", () => modal.close());
  modal.addEventListener("click", (e) => {
    if (e.target === modal) modal.close();
  });

  // ------------------------------------------------------------------------
  // Proof Loading & Switching
  // ------------------------------------------------------------------------

  async function loadProof(proofId, opts = {}) {
    const entry =
      state.manifest.proofs.find((p) => p.id === proofId) || state.manifest.proofs[0];
    if (!entry) return;

    state.proofEntry = entry;
    proofSelect.value = entry.id;

    let data = state.cache.get(entry.id);
    if (!data) {
      pageTitle.textContent = entry.title || "Loading…";
      pageLede.textContent = "";
      contractRoot.innerHTML = "";
      colophonEl.innerHTML = "";
      proofCanvas.innerHTML = "";

      const resp = await fetch(entry.dataPath);
      if (!resp.ok) {
        throw new Error(`Failed to load ${entry.dataPath} (HTTP ${resp.status})`);
      }
      data = await resp.json();
      state.cache.set(entry.id, data);
    }

    state.data = data;
    state.filter = "all";
    state.selectedId = null;
    state.reqById = new Map();
    state.secById = new Map();

    for (const sec of data.sections || []) {
      state.secById.set(sec.id, sec);
      for (const r of sec.requirements || []) {
        state.reqById.set(r.id, r);
      }
    }

    const meta = getMeta();
    document.title = meta.documentTitle;
    pageTitle.textContent = meta.title;
    pageLede.innerHTML = meta.ledeHtml;
    typesetMath(pageLede);

    renderFilterBar();
    renderContractList();
    renderColophon();

    const requestedReq = opts.reqId || "";
    const firstReq =
      data.sections && data.sections[0] && data.sections[0].requirements[0]
        ? data.sections[0].requirements[0].id
        : null;
    const initialId =
      requestedReq && state.reqById.has(requestedReq) ? requestedReq : firstReq;

    if (initialId) {
      selectRequirement(initialId, {
        scrollList: Boolean(requestedReq && state.reqById.has(requestedReq)),
        push: Boolean(opts.push),
        skipUrl: Boolean(opts.skipUrl),
      });
    }
  }

  function showLoadError(err) {
    pageTitle.textContent = "Unable to load proof";
    pageLede.textContent = "";
    proofCanvas.innerHTML = `
      <div class="load-error">
        <strong>Could not load proof data.</strong>
        <p>${escapeHtml(err && err.message ? err.message : String(err))}</p>
        <p>If viewing locally, serve the repository root over HTTP (e.g. <code>python3 -m http.server 8000</code>).</p>
      </div>
    `;
  }

  // ------------------------------------------------------------------------
  // Events & Keyboard Navigation
  // ------------------------------------------------------------------------

  proofSelect.addEventListener("change", () => {
    loadProof(proofSelect.value, { push: true }).catch(showLoadError);
  });

  filterBar.addEventListener("click", (e) => {
    const btn = e.target.closest(".filter-link");
    if (!btn) return;
    state.filter = btn.dataset.filter;
    filterBar.querySelectorAll(".filter-link").forEach((b) => {
      b.classList.toggle("is-active", b.dataset.filter === state.filter);
    });
    renderContractList();
    const visible = visibleReqIds();
    if (visible.length > 0 && (!state.selectedId || !visible.includes(state.selectedId))) {
      selectRequirement(visible[0]);
    }
  });

  document.addEventListener("click", (e) => {
    const wBtn = e.target.closest("[data-witness]");
    if (wBtn) {
      e.stopPropagation();
      openWitnessModal(wBtn.dataset.witness, wBtn.dataset.witnessType || "code");
      return;
    }

    const selBtn = e.target.closest("[data-select-req]");
    if (selBtn) {
      e.stopPropagation();
      selectRequirement(selBtn.dataset.selectReq, { scrollList: true });
    }
  });

  document.addEventListener("keydown", (e) => {
    if (modal.open) return;
    if (e.target && /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) return;

    if (e.key === "ArrowDown" || e.key === "j" || e.key === "ArrowUp" || e.key === "k") {
      const visible = visibleReqIds();
      if (visible.length === 0) return;
      const idx = visible.indexOf(state.selectedId);
      const delta = e.key === "ArrowDown" || e.key === "j" ? 1 : -1;
      const nextIdx = idx === -1 ? 0 : Math.max(0, Math.min(visible.length - 1, idx + delta));
      if (nextIdx !== idx) {
        e.preventDefault();
        selectRequirement(visible[nextIdx], { scrollList: true });
      }
    }
  });

  window.addEventListener("popstate", () => {
    if (!state.manifest) return;
    const pid = getUrlProofId() || state.manifest.defaultProof;
    const rid = getUrlReqId();
    if (state.proofEntry && pid === state.proofEntry.id) {
      if (rid && state.reqById.has(rid)) {
        selectRequirement(rid, { scrollList: true, skipUrl: true });
      }
    } else {
      loadProof(pid, { reqId: rid, skipUrl: true }).catch(showLoadError);
    }
  });

  // ------------------------------------------------------------------------
  // Bootstrap
  // ------------------------------------------------------------------------

  async function boot() {
    try {
      const resp = await fetch(MANIFEST_URL);
      if (!resp.ok) throw new Error(`Failed to load ${MANIFEST_URL} (HTTP ${resp.status})`);
      state.manifest = await resp.json();

      proofSelect.innerHTML = "";
      for (const entry of state.manifest.proofs || []) {
        const opt = document.createElement("option");
        opt.value = entry.id;
        opt.textContent = entry.shortTitle || entry.title || entry.id;
        proofSelect.appendChild(opt);
      }

      const initialProof = getUrlProofId() || state.manifest.defaultProof;
      const initialReq = getUrlReqId();
      await loadProof(initialProof, { reqId: initialReq });
    } catch (err) {
      showLoadError(err);
    }
  }

  if (document.readyState === "complete") {
    boot();
  } else {
    window.addEventListener("load", boot);
  }
})();
