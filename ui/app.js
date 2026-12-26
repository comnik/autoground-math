/* ==========================================================================
   autoground math — Paper-first explorer
   LHS: official paper with extracted claim overlays
   RHS: Lean formalization linked to the selected claim / contract clause
   ========================================================================== */

(function () {
  "use strict";

  const MANIFEST_URL = "proofs/manifest.json";

  const state = {
    manifest: null,
    proofEntry: null,
    data: null,
    regions: null,
    paperHtml: "",
    view: "html",
    selectedClaimId: null,
    selectedReqId: null,
    hoverClaimId: null,
    activeFile: "lean/BSD.lean",
    leanCache: new Map(),
    reqById: new Map(),
    claimById: new Map(),
    reqByClaim: new Map(),
  };

  const pageTitle = document.getElementById("page-title");
  const topbarMeta = document.getElementById("topbar-meta");
  const paperHtmlRoot = document.getElementById("paper-html-root");
  const paperScanRoot = document.getElementById("paper-scan-root");
  const paperScroll = document.getElementById("paper-scroll");
  const inspector = document.getElementById("inspector");
  const fileTabs = document.getElementById("file-tabs");
  const leanCode = document.getElementById("lean-code");
  const leanScroll = document.getElementById("lean-scroll");
  const pdfLink = document.getElementById("pdf-link");

  function resolveAssetPath(relPath) {
    if (!relPath) return "";
    if (/^(https?:)?\/\//i.test(relPath) || relPath.startsWith("/")) return relPath;
    const base = (state.proofEntry && state.proofEntry.basePath) || "";
    if (!base) return relPath;
    return `${base.replace(/\/+$/, "")}/${relPath.replace(/^\/+/, "")}`;
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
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

  function updateUrl(claimId, push) {
    try {
      const url = new URL(window.location.href);
      url.hash = claimId ? `#${encodeURIComponent(claimId)}` : "";
      if (push) history.pushState(null, "", url.toString());
      else history.replaceState(null, "", url.toString());
    } catch (_e) {}
  }

  function getUrlClaimId() {
    const raw = window.location.hash.replace(/^#/, "");
    return raw ? decodeURIComponent(raw) : "";
  }

  function indexData() {
    state.reqById = new Map();
    state.claimById = new Map();
    state.reqByClaim = new Map();

    for (const sec of state.data.sections || []) {
      for (const req of sec.requirements || []) {
        req.section = sec;
        state.reqById.set(req.id, req);
      }
    }

    for (const claim of state.regions.claims || []) {
      state.claimById.set(claim.id, claim);
      state.reqByClaim.set(claim.id, claim.requirementIds || []);
    }
  }

  function primaryReqForClaim(claimId) {
    const ids = state.reqByClaim.get(claimId) || [];
    if (state.selectedReqId && ids.includes(state.selectedReqId)) return state.selectedReqId;
    return ids[0] || null;
  }

  function relatedClaimIds() {
    const ids = new Set();
    if (state.selectedClaimId) ids.add(state.selectedClaimId);
    if (state.selectedReqId) {
      const reqMap = (state.regions.requirements || []).find((r) => r.id === state.selectedReqId);
      for (const cid of (reqMap && reqMap.claimIds) || []) ids.add(cid);
    }
    return ids;
  }

  function leanKeysForSelection() {
    const keys = new Set();
    if (state.selectedReqId) {
      const reqMap = (state.regions.requirements || []).find((r) => r.id === state.selectedReqId);
      for (const k of (reqMap && reqMap.lean) || []) keys.add(k);
    }
    if (state.selectedClaimId) {
      const claim = state.claimById.get(state.selectedClaimId);
      for (const k of (claim && claim.lean) || []) keys.add(k);
    }
    return [...keys];
  }

  function declarationsForKeys(keys) {
    const decls = state.regions.leanDeclarations || {};
    return keys.map((k) => decls[k]).filter(Boolean);
  }

  function highlightLeanSource(src) {
    return src
      .split("\n")
      .map((line) => {
        const escaped = escapeHtml(line);
        if (/^\s*(\/\-|\-\-)/.test(line) || /^\s*$/.test(line) && false) {
          return `<span class="tok-cmt">${escaped}</span>`;
        }
        if (/^\s*\/\-/.test(line) || /^\s*\-\-/.test(line) || /^\s*\#/.test(line)) {
          return `<span class="tok-cmt">${escaped}</span>`;
        }
        return escaped
          .replace(/\b(theorem|lemma|def|abbrev|structure|class|instance|inductive|namespace|end|variable|open|noncomputable|protected|public|import|by|sorry)\b/g, '<span class="tok-kw">$1</span>');
      });
  }

  function renderPaperHtml() {
    paperHtmlRoot.innerHTML = state.paperHtml;
    const reqByClaim = state.reqByClaim;
    paperHtmlRoot.querySelectorAll(".claim[data-claim]").forEach((el) => {
      const claimId = el.dataset.claim;
      const reqIds = reqByClaim.get(claimId) || [];
      const numbers = reqIds
        .map((id) => state.reqById.get(id))
        .filter(Boolean)
        .map((r) => r.number);
      el.setAttribute(
        "aria-label",
        numbers.length ? `Claim ${claimId}, contract ${numbers.join(", ")}` : `Claim ${claimId}`
      );
    });
    typesetMath(paperHtmlRoot);
  }

  function renderScanView() {
    const pages = (state.regions.document && state.regions.document.pages) || [];
    const claims = state.regions.claims || [];
    paperScanRoot.innerHTML = `<div class="scan-stack">${pages
      .map((page) => {
        const boxes = [];
        for (const claim of claims) {
          for (const box of claim.boxes || []) {
            if (box.page !== page.page) continue;
            boxes.push(`
              <button type="button" class="scan-box" data-claim="${escapeHtml(claim.id)}"
                style="left:${box.x * 100}%;top:${box.y * 100}%;width:${box.w * 100}%;height:${box.h * 100}%"
                aria-label="Claim ${escapeHtml(claim.id)}">
                <span class="scan-box-label">${escapeHtml(claim.id.replace(/^p[12]_/, ""))}</span>
              </button>
            `);
          }
        }
        return `
          <figure class="scan-page" data-page="${page.page}">
            <img src="${escapeHtml(resolveAssetPath(page.image))}" alt="Official paper, page ${page.page}" />
            ${boxes.join("")}
          </figure>
        `;
      })
      .join("")}</div>`;
  }

  function applyClaimClasses() {
    const related = relatedClaimIds();
    const selected = state.selectedClaimId;
    const hover = state.hoverClaimId;

    const paint = (el, claimId) => {
      el.classList.toggle("is-selected", claimId === selected);
      el.classList.toggle("is-related", related.has(claimId) && claimId !== selected);
      el.classList.toggle("is-hover", claimId === hover);
    };

    paperHtmlRoot.querySelectorAll(".claim[data-claim]").forEach((el) => paint(el, el.dataset.claim));
    paperScanRoot.querySelectorAll(".scan-box[data-claim]").forEach((el) => paint(el, el.dataset.claim));
  }

  function renderInspector() {
    const claimId = state.selectedClaimId;
    if (!claimId) {
      inspector.innerHTML = `<p class="inspector-empty">Select a claim on the paper to see the matching contract clause and Lean declarations.</p>`;
      return;
    }

    const truth = (state.data.truthNodes || {})[claimId];
    const reqId = state.selectedReqId || primaryReqForClaim(claimId);
    const req = reqId ? state.reqById.get(reqId) : null;
    const relatedReqs = (state.reqByClaim.get(claimId) || [])
      .map((id) => state.reqById.get(id))
      .filter(Boolean);
    const decls = declarationsForKeys(leanKeysForSelection());
    const isCert = req && req.lean && req.lean.category === "certified";

    const statusHtml = req
      ? `<span class="inspector-status ${isCert ? "inspector-status--ok" : "inspector-status--flag"}">${
          isCert ? "✓ Lean certified" : `? ${escapeHtml(categoryLabel(req.lean.category))}`
        }</span>`
      : "";

    inspector.innerHTML = `
      <div class="inspector-kicker">
        <span>${escapeHtml(claimId)}</span>
        ${req ? `<span class="inspector-num">§${escapeHtml(req.section.numeral)} · ${escapeHtml(req.number)}</span>` : ""}
        ${statusHtml}
      </div>
      <p class="inspector-claim">${truth ? truth.html : escapeHtml(claimId)}</p>
      ${
        req
          ? `<p class="inspector-contract"><strong>Contract ${escapeHtml(req.number)}.</strong> ${escapeHtml(req.latex || req.text)}</p>`
          : ""
      }
      ${
        req && req.lean && req.lean.note
          ? `<div class="inspector-note">${req.lean.note}</div>`
          : ""
      }
      ${
        relatedReqs.length
          ? `<div class="req-pills">${relatedReqs
              .map(
                (r) =>
                  `<button type="button" class="pill${r.id === reqId ? " is-active" : ""}" data-req="${escapeHtml(r.id)}">${escapeHtml(r.number)}</button>`
              )
              .join("")}</div>`
          : ""
      }
      ${
        decls.length
          ? `<div class="lean-pills" style="margin-top:0.5rem">${decls
              .map(
                (d) =>
                  `<button type="button" class="pill" data-lean-file="${escapeHtml(d.file)}" data-lean-line="${d.startLine}">${escapeHtml(d.label)}</button>`
              )
              .join("")}</div>`
          : ""
      }
    `;
    typesetMath(inspector);
  }

  function renderFileTabs() {
    const files = state.regions.leanFiles || [];
    const hitFiles = new Set(declarationsForKeys(leanKeysForSelection()).map((d) => d.file));
    fileTabs.innerHTML = files
      .map((f) => {
        const active = f.path === state.activeFile ? " is-active" : "";
        const hit = hitFiles.has(f.path) ? " has-hit" : "";
        return `<button type="button" class="file-tab${active}${hit}" data-file="${escapeHtml(f.path)}" role="tab">${escapeHtml(f.label)}</button>`;
      })
      .join("");
  }

  async function ensureLeanFile(path) {
    if (state.leanCache.has(path)) return state.leanCache.get(path);
    const resp = await fetch(resolveAssetPath(path));
    if (!resp.ok) throw new Error(`Failed to load ${path}`);
    const text = await resp.text();
    state.leanCache.set(path, text);
    return text;
  }

  async function renderLean() {
    const path = state.activeFile;
    renderFileTabs();
    let text;
    try {
      text = await ensureLeanFile(path);
    } catch (err) {
      leanCode.innerHTML = `<div class="load-error">${escapeHtml(err.message)}</div>`;
      return;
    }

    const decls = declarationsForKeys(leanKeysForSelection()).filter((d) => d.file === path);
    const hitLines = new Set();
    for (const d of decls) {
      for (let n = d.startLine; n <= d.endLine; n += 1) hitLines.add(n);
    }

    const highlighted = highlightLeanSource(text);
    leanCode.innerHTML = highlighted
      .map((html, idx) => {
        const n = idx + 1;
        const hit = hitLines.has(n);
        const selected = hit && state.selectedClaimId;
        return `<div class="lean-line${hit ? " is-hit" : ""}${selected ? " is-selected" : ""}" data-line="${n}" ${
          hit ? `data-hit="1"` : ""
        }><span class="lean-ln">${n}</span><span class="lean-src">${html}</span></div>`;
      })
      .join("");

    const firstHit = decls[0];
    if (firstHit) {
      const lineEl = leanCode.querySelector(`.lean-line[data-line="${firstHit.startLine}"]`);
      if (lineEl) {
        scrollChildInto(leanScroll, lineEl);
        requestAnimationFrame(() => scrollChildInto(leanScroll, lineEl));
      }
    } else {
      leanScroll.scrollTo({ top: 0 });
    }
  }

  function scrollChildInto(container, el) {
    const c = container.getBoundingClientRect();
    const e = el.getBoundingClientRect();
    const top = container.scrollTop + (e.top - c.top) - container.clientHeight / 2 + e.height / 2;
    container.scrollTop = Math.max(0, top);
  }

  function scrollPaperToClaim(claimId) {
    const htmlEl = paperHtmlRoot.querySelector(`#claim-${CSS.escape(claimId)}`);
    const scanEl = paperScanRoot.querySelector(`.scan-box[data-claim="${CSS.escape(claimId)}"]`);
    const el = state.view === "scan" ? scanEl : htmlEl;
    if (el) scrollChildInto(paperScroll, el);
  }

  async function selectClaim(claimId, opts = {}) {
    if (!state.claimById.has(claimId)) return;
    state.selectedClaimId = claimId;
    if (opts.reqId && (state.reqByClaim.get(claimId) || []).includes(opts.reqId)) {
      state.selectedReqId = opts.reqId;
    } else if (!opts.keepReq) {
      state.selectedReqId = primaryReqForClaim(claimId);
    }

    const decls = declarationsForKeys(leanKeysForSelection());
    if (decls.length && !opts.keepFile) {
      state.activeFile = decls[0].file;
    }

    applyClaimClasses();
    renderInspector();
    await renderLean();

    if (opts.scrollPaper) {
      requestAnimationFrame(() => scrollPaperToClaim(claimId));
    }
    if (!opts.skipUrl) updateUrl(claimId, Boolean(opts.push));
  }

  function setView(view) {
    state.view = view;
    const html = view === "html";
    paperHtmlRoot.hidden = !html;
    paperScanRoot.hidden = html;
    document.querySelectorAll(".view-btn").forEach((btn) => {
      const active = btn.dataset.view === view;
      btn.classList.toggle("is-active", active);
      btn.setAttribute("aria-selected", active ? "true" : "false");
    });
    if (state.selectedClaimId) scrollPaperToClaim(state.selectedClaimId);
  }

  function bindPaperEvents(root) {
    root.addEventListener("click", (e) => {
      const el = e.target.closest("[data-claim]");
      if (!el) return;
      if (typeof el.focus === "function") el.focus({ preventScroll: true });
      selectClaim(el.dataset.claim, { push: true, scrollPaper: true });
    });
    root.addEventListener("mouseover", (e) => {
      const el = e.target.closest("[data-claim]");
      const id = el ? el.dataset.claim : null;
      if (id === state.hoverClaimId) return;
      state.hoverClaimId = id;
      applyClaimClasses();
    });
    root.addEventListener("mouseleave", () => {
      state.hoverClaimId = null;
      applyClaimClasses();
    });
    root.addEventListener("keydown", (e) => {
      if (e.key !== "Enter" && e.key !== " ") return;
      const el = e.target.closest("[data-claim]");
      if (!el) return;
      e.preventDefault();
      selectClaim(el.dataset.claim, { push: true });
    });
  }

  async function loadProof() {
    const entry = state.manifest.proofs[0];
    state.proofEntry = entry;
    const base = entry.basePath;

    const [dataResp, regionsResp, paperResp] = await Promise.all([
      fetch(entry.dataPath),
      fetch(`${base}/paper_regions.json`),
      fetch(`${base}/paper.html`),
    ]);
    if (!dataResp.ok) throw new Error(`Failed to load ${entry.dataPath}`);
    if (!regionsResp.ok) throw new Error(`Failed to load ${base}/paper_regions.json`);
    if (!paperResp.ok) throw new Error(`Failed to load ${base}/paper.html`);

    state.data = await dataResp.json();
    state.regions = await regionsResp.json();
    state.paperHtml = await paperResp.text();
    indexData();

    const meta = state.data.meta || {};
    document.title = meta.documentTitle || "autoground math";
    pageTitle.textContent = meta.title || entry.title;
    const summary = state.data.summary || {};
    topbarMeta.textContent = `${summary.totalRequirements || 24} contract clauses · ${
      (state.regions.claims || []).length
    } paper claims`;
    if (state.regions.document && state.regions.document.pdf) {
      pdfLink.href = resolveAssetPath(state.regions.document.pdf);
    }

    renderPaperHtml();
    renderScanView();
    applyClaimClasses();
    renderInspector();
    await renderLean();

    const requested = getUrlClaimId();
    const initial =
      requested && state.claimById.has(requested)
        ? requested
        : "p1_ec_has_rat_pt";
    await selectClaim(initial, { scrollPaper: Boolean(requested), skipUrl: !requested });
  }

  function showLoadError(err) {
    pageTitle.textContent = "Unable to load proof";
    paperHtmlRoot.innerHTML = `
      <div class="load-error">
        <strong>Could not load the paper explorer.</strong>
        <p>${escapeHtml(err && err.message ? err.message : String(err))}</p>
        <p>Serve the repository root over HTTP, e.g. <code>python3 -m http.server 8000</code>.</p>
      </div>
    `;
  }

  document.querySelector(".view-toggle").addEventListener("click", (e) => {
    const btn = e.target.closest(".view-btn");
    if (!btn) return;
    setView(btn.dataset.view);
  });

  fileTabs.addEventListener("click", async (e) => {
    const btn = e.target.closest(".file-tab");
    if (!btn) return;
    state.activeFile = btn.dataset.file;
    await renderLean();
  });

  inspector.addEventListener("click", async (e) => {
    const reqBtn = e.target.closest("[data-req]");
    if (reqBtn) {
      state.selectedReqId = reqBtn.dataset.req;
      const reqMap = (state.regions.requirements || []).find((r) => r.id === state.selectedReqId);
      if (reqMap && reqMap.claimIds && reqMap.claimIds.length) {
        await selectClaim(reqMap.claimIds[0], {
          reqId: state.selectedReqId,
          keepReq: true,
          scrollPaper: true,
          push: true,
        });
      }
      return;
    }
    const leanBtn = e.target.closest("[data-lean-file]");
    if (leanBtn) {
      state.activeFile = leanBtn.dataset.leanFile;
      await renderLean();
    }
  });

  leanCode.addEventListener("click", (e) => {
    const line = e.target.closest(".lean-line.is-hit");
    if (!line) return;
    const n = Number(line.dataset.line);
    const decls = state.regions.leanDeclarations || {};
    let matchedKey = null;
    for (const [key, d] of Object.entries(decls)) {
      if (d.file === state.activeFile && n >= d.startLine && n <= d.endLine) {
        matchedKey = key;
        break;
      }
    }
    if (!matchedKey) return;
    const claim = (state.regions.claims || []).find((c) => (c.lean || []).includes(matchedKey));
    const req = (state.regions.requirements || []).find((r) => (r.lean || []).includes(matchedKey));
    if (claim) {
      selectClaim(claim.id, {
        reqId: req ? req.id : undefined,
        keepFile: true,
        scrollPaper: true,
        push: true,
      });
    }
  });

  document.addEventListener("keydown", (e) => {
    if (e.target && /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) return;
    if (e.key !== "ArrowDown" && e.key !== "j" && e.key !== "ArrowUp" && e.key !== "k") return;
    const ids = (state.regions && state.regions.claims ? state.regions.claims : []).map((c) => c.id);
    if (!ids.length) return;
    const idx = ids.indexOf(state.selectedClaimId);
    const delta = e.key === "ArrowDown" || e.key === "j" ? 1 : -1;
    const next = ids[Math.max(0, Math.min(ids.length - 1, (idx === -1 ? 0 : idx) + delta))];
    if (next && next !== state.selectedClaimId) {
      e.preventDefault();
      selectClaim(next, { scrollPaper: true, push: true });
    }
  });

  window.addEventListener("popstate", () => {
    const id = getUrlClaimId();
    if (id && state.claimById.has(id)) {
      selectClaim(id, { scrollPaper: true, skipUrl: true });
    }
  });

  bindPaperEvents(paperHtmlRoot);
  bindPaperEvents(paperScanRoot);

  async function boot() {
    try {
      const resp = await fetch(MANIFEST_URL);
      if (!resp.ok) throw new Error(`Failed to load ${MANIFEST_URL}`);
      state.manifest = await resp.json();
      await loadProof();
    } catch (err) {
      showLoadError(err);
    }
  }

  if (document.readyState === "complete") boot();
  else window.addEventListener("load", boot);
})();
