/* ==========================================================================
   autoground math — Paper-first certificate explorer
   LHS: official paper with extracted claim overlays
   RHS: master audit checklist (divergences -> bridges -> scope -> direct)
        with master -> detail drill-down for claims and bridges,
        local review state, and Markdown review export.
   ========================================================================== */

(function () {
  "use strict";

  const MANIFEST_PATH = "proofs/manifest.json";

  const BRIDGE_CLASS_ORDER = { classical: 0, analytic: 1, definition: 2 };
  const BRIDGE_SHORT_LABEL = {
    classical: "Classical",
    analytic: "Analytic",
    definition: "Definition",
  };

  const state = {
    manifest: null,
    proofEntry: null,
    data: null,
    regions: null,
    paperHtml: "",

    // Navigation: "checklist" | "claim" | "bridge"
    view: "checklist",
    selectedClaimId: null,
    selectedReqId: null,
    selectedBridgeId: null,
    hoverClaimIds: new Set(),

    // Filters & disclosures
    filter: "all",
    bridgeClassFilter: "all",
    theoremOpen: false,
    scopeOpen: true,
    directOpen: false,
    noteOpen: false,
    trustOpen: false,
    fullFileOpen: false,
    activeFile: "",
    checklistScrollTop: 0,

    // Cached files & reports
    checkReports: {},
    leanCache: new Map(),

    // Indexes
    reqById: new Map(),
    claimById: new Map(),
    reqByClaim: new Map(),
    claimsByReq: new Map(),
    bridgeById: new Map(),
    bridgeList: [],
    priorityItems: [],

    // Review state persisted in localStorage: { [key]: { status?, note? } }
    review: {},
    copyFeedbackTimer: null,
  };

  const pageTitle = document.getElementById("page-title");
  const paperHtmlRoot = document.getElementById("paper-html-root");
  const paperScroll = document.getElementById("paper-scroll");
  const rhsStack = document.getElementById("rhs-stack");
  const inspector = document.getElementById("inspector");
  const fileTabs = document.getElementById("file-tabs");
  const leanCode = document.getElementById("lean-code");
  const leanScroll = document.getElementById("lean-scroll");
  const fullFile = document.getElementById("full-file");
  const trustPill = document.getElementById("trust-pill");
  const trustDrawer = document.getElementById("trust-drawer");
  const topbar = document.getElementById("topbar");

  /* --- URL & asset helpers ------------------------------------------------ */

  function requestedProofId() {
    const fromDom = document.documentElement.getAttribute("data-proof-id");
    if (fromDom) return fromDom;
    const parts = window.location.pathname.split("/").filter(Boolean);
    if (!parts.length) return "";
    const last = parts[parts.length - 1];
    if (last === "index.html" && parts.length >= 2) return parts[parts.length - 2];
    return last;
  }

  function siteRootUrl() {
    const proofId = requestedProofId();
    const url = new URL(window.location.href);
    let path = url.pathname;
    if (path.endsWith("/index.html")) path = path.slice(0, -"index.html".length);
    if (!path.endsWith("/")) path += "/";
    if (proofId) {
      const suffix = `/${proofId}/`;
      if (path.endsWith(suffix)) path = path.slice(0, -proofId.length - 1);
    }
    if (!path.endsWith("/")) path += "/";
    return `${url.origin}${path}`;
  }

  function siteUrl(relPath) {
    if (!relPath) return "";
    if (/^(https?:)?\/\//i.test(relPath)) return relPath;
    return new URL(String(relPath).replace(/^\/+/, ""), siteRootUrl()).href;
  }

  function resolveAssetPath(relPath) {
    if (!relPath) return "";
    if (/^(https?:)?\/\//i.test(relPath) || relPath.startsWith("/")) return relPath;
    const base = (state.proofEntry && state.proofEntry.basePath) || "";
    const joined = base
      ? `${base.replace(/\/+$/, "")}/${relPath.replace(/^\/+/, "")}`
      : relPath;
    return siteUrl(joined);
  }

  function escapeHtml(str) {
    return String(str == null ? "" : str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function stripHtml(str) {
    return String(str == null ? "" : str).replace(/<[^>]+>/g, " ").replace(/\s+/g, " ").trim();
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

  function humanizeId(id, stripPrefixes) {
    let s = String(id || "");
    for (const prefix of stripPrefixes || []) {
      if (s.startsWith(prefix)) {
        s = s.slice(prefix.length);
        break;
      }
    }
    const words = s.split("_").filter(Boolean);
    const acron = new Set(["bsd", "sha", "wc", "fg", "rat", "np", "ap", "holo"]);
    const mapWord = {
      bsd: "BSD",
      sha: "Sha",
      wc: "Weil–Châtelet",
      fg: "finitely generated",
      rat: "ℚ",
      np: "N_p",
      ap: "a_p",
      holo: "holomorphic",
      submod: "submodule",
      finrank: "finrank",
    };
    return words
      .map((w, idx) => {
        if (mapWord[w]) return mapWord[w];
        if (acron.has(w)) return w.toUpperCase();
        return idx === 0 ? w.charAt(0).toUpperCase() + w.slice(1) : w;
      })
      .join(" ");
  }

  function categoryLabel(cat) {
    switch (cat) {
      case "certified":
        return "direct match";
      case "divergence":
        return "literal divergence";
      case "background":
        return "bridge-backed";
      case "scope":
        return "scope nuance";
      case "out_of_scope":
        return "out of scope";
      default:
        return cat || "flagged";
    }
  }

  /* --- URL hash routing --------------------------------------------------- */

  function updateUrl(hashVal, push) {
    try {
      const url = new URL(window.location.href);
      url.searchParams.delete("swap");
      url.hash = hashVal ? `#${encodeURIComponent(hashVal)}` : "";
      if (push) history.pushState(null, "", url.toString());
      else history.replaceState(null, "", url.toString());
    } catch (_e) {}
  }

  function getUrlTarget() {
    const raw = window.location.hash.replace(/^#/, "");
    if (!raw) return null;
    const decoded = decodeURIComponent(raw);
    if (decoded.startsWith("bridge:")) {
      return { view: "bridge", id: decoded.slice("bridge:".length) };
    }
    return { view: "claim", id: decoded };
  }

  /* --- Local review storage ----------------------------------------------- */

  function reviewStorageKey() {
    const id = (state.proofEntry && state.proofEntry.id) || requestedProofId() || "default";
    return `autoground.review.v1.${id}`;
  }

  function loadReviewState() {
    try {
      const raw = localStorage.getItem(reviewStorageKey());
      state.review = raw ? JSON.parse(raw) || {} : {};
    } catch (_e) {
      state.review = {};
    }
  }

  function saveReviewState() {
    try {
      localStorage.setItem(reviewStorageKey(), JSON.stringify(state.review));
    } catch (_e) {}
  }

  function itemKey(type, id) {
    return `${type}:${id}`;
  }

  function defaultItemStatus(type, id) {
    if (type === "claim" && claimCategory(id) === "certified") return "checked";
    return "unchecked";
  }

  function getItemReview(type, id) {
    const key = itemKey(type, id);
    const saved = state.review[key] || {};
    return {
      status: saved.status || defaultItemStatus(type, id),
      note: saved.note || "",
      customized: Boolean(saved.status || (saved.note && saved.note.trim())),
    };
  }

  function setItemStatus(type, id, nextStatus) {
    const key = itemKey(type, id);
    const prev = state.review[key] || {};
    const def = defaultItemStatus(type, id);
    const updated = { ...prev };
    if (nextStatus === def) delete updated.status;
    else updated.status = nextStatus;
    if (!updated.status && !(updated.note && updated.note.trim())) delete state.review[key];
    else state.review[key] = updated;
    saveReviewState();
  }

  function setItemNote(type, id, noteText) {
    const key = itemKey(type, id);
    const prev = state.review[key] || {};
    const updated = { ...prev };
    if (noteText && noteText.length) updated.note = noteText;
    else delete updated.note;
    if (!updated.status && !(updated.note && updated.note.trim())) delete state.review[key];
    else state.review[key] = updated;
    saveReviewState();
  }

  function hasAnyCustomReview() {
    return Object.keys(state.review).length > 0;
  }

  function resetReviewState() {
    state.review = {};
    saveReviewState();
  }

  function priorityStats() {
    let checked = 0;
    let flagged = 0;
    for (const item of state.priorityItems) {
      const r = getItemReview(item.type, item.id);
      if (r.status === "checked") checked += 1;
      else if (r.status === "flagged") flagged += 1;
    }
    return {
      total: state.priorityItems.length,
      checked,
      flagged,
      remaining: state.priorityItems.length - checked - flagged,
    };
  }

  /* --- Data indexing ------------------------------------------------------ */

  function indexData() {
    state.reqById = new Map();
    state.claimById = new Map();
    state.reqByClaim = new Map();
    state.claimsByReq = new Map();
    state.bridgeById = new Map();

    for (const sec of state.data.sections || []) {
      for (const req of sec.requirements || []) {
        req.section = sec;
        state.reqById.set(req.id, req);
      }
    }

    for (const claim of state.regions.claims || []) {
      state.claimById.set(claim.id, claim);
      state.reqByClaim.set(claim.id, claim.requirementIds || []);
      for (const rid of claim.requirementIds || []) {
        if (!state.claimsByReq.has(rid)) state.claimsByReq.set(rid, []);
        state.claimsByReq.get(rid).push(claim.id);
      }
    }

    for (const reqMap of state.regions.requirements || []) {
      if (!state.claimsByReq.has(reqMap.id)) state.claimsByReq.set(reqMap.id, []);
      for (const cid of reqMap.claimIds || []) {
        const list = state.claimsByReq.get(reqMap.id);
        if (!list.includes(cid)) list.push(cid);
      }
    }

    // Build deduplicated bridge index
    const catalog =
      (state.data && state.data.bridgeCatalog) ||
      (state.regions && state.regions.bridgeCatalog) ||
      {};
    const leanNodes = (state.data && state.data.leanNodes) || {};
    const directClaimsByBridge = new Map();

    for (const claim of state.regions.claims || []) {
      for (const bid of claim.bridges || []) {
        if (!directClaimsByBridge.has(bid)) directClaimsByBridge.set(bid, []);
        directClaimsByBridge.get(bid).push(claim.id);
      }
    }

    // Collect all bridge IDs from catalog + claims
    const allBridgeIds = new Set([...Object.keys(catalog), ...directClaimsByBridge.keys()]);

    // For bridges not directly tagged on a claim in paper_regions.json, locate their most specific requirements
    const reqsByBridge = new Map();
    for (const req of state.reqById.values()) {
      for (const bid of (req.lean && req.lean.bridges) || []) {
        if (!reqsByBridge.has(bid)) reqsByBridge.set(bid, []);
        reqsByBridge.get(bid).push(req);
      }
    }

    const bridges = [];
    for (const bid of allBridgeIds) {
      const meta = catalog[bid] || {};
      const node = leanNodes[bid] || {};
      let kind = meta.class || "";
      if (!kind) {
        if (bid.startsWith("bridge_classical_")) kind = "classical";
        else if (bid.startsWith("bridge_analytic_")) kind = "analytic";
        else if (bid.startsWith("bridge_definition_")) kind = "definition";
        else kind = "classical";
      }

      let claimIds = [...(directClaimsByBridge.get(bid) || [])];
      if (!claimIds.length) {
        const reqs = reqsByBridge.get(bid) || [];
        // Prefer requirements whose note explicitly mentions this bridge, or lowest bridge count
        const explicit = reqs.filter((r) => (r.lean && r.lean.note || "").includes(bid));
        const chosen = explicit.length
          ? explicit
          : reqs.filter((r) => ((r.lean && r.lean.bridges) || []).length <= 3);
        const pool = chosen.length ? chosen : reqs;
        const set = new Set();
        for (const r of pool) {
          for (const cid of state.claimsByReq.get(r.id) || []) {
            if (primaryReqForClaim(cid) === r.id) set.add(cid);
          }
        }
        if (!set.size) {
          for (const r of pool) {
            for (const cid of state.claimsByReq.get(r.id) || []) set.add(cid);
          }
        }
        claimIds = [...set];
      }

      const declSet = new Set();
      for (const cid of claimIds) {
        const c = state.claimById.get(cid);
        if (!c) continue;
        for (const k of (c.theorem && c.theorem.decls) || []) declSet.add(k);
        for (const k of c.definedBy || []) declSet.add(k);
      }

      const bridge = {
        id: bid,
        kind,
        kindLabel: meta.label || BRIDGE_SHORT_LABEL[kind] || "Bridge",
        shortKind: BRIDGE_SHORT_LABEL[kind] || "Bridge",
        title: humanizeId(bid, [
          "bridge_classical_",
          "bridge_analytic_",
          "bridge_definition_",
          "bridge_",
        ]),
        text: node.text || stripHtml(node.html) || bid,
        html: node.html || escapeHtml(node.text || bid),
        claimIds,
        declKeys: [...declSet],
      };
      state.bridgeById.set(bid, bridge);
      bridges.push(bridge);
    }

    bridges.sort((a, b) => {
      const ca = BRIDGE_CLASS_ORDER[a.kind] ?? 9;
      const cb = BRIDGE_CLASS_ORDER[b.kind] ?? 9;
      if (ca !== cb) return ca - cb;
      if (b.claimIds.length !== a.claimIds.length) return b.claimIds.length - a.claimIds.length;
      return a.id.localeCompare(b.id);
    });
    state.bridgeList = bridges;

    // Build ordered priority review items: Divergences first, then Bridges
    const divClaims = (state.regions.claims || []).filter((c) => claimCategory(c.id) === "divergence");
    state.priorityItems = [
      ...divClaims.map((c) => ({ type: "claim", id: c.id, key: itemKey("claim", c.id) })),
      ...state.bridgeList.map((b) => ({ type: "bridge", id: b.id, key: itemKey("bridge", b.id) })),
    ];
  }

  function primaryReqForClaim(claimId) {
    const ids = state.reqByClaim.get(claimId) || [];
    if (state.selectedReqId && ids.includes(state.selectedReqId)) return state.selectedReqId;
    return ids[0] || null;
  }

  function claimCategory(claimId) {
    const reqIds = state.reqByClaim.get(claimId) || [];
    const primary = reqIds[0] ? state.reqById.get(reqIds[0]) : null;
    return (primary && primary.lean && primary.lean.category) || "certified";
  }

  function matchesFilter(claimId) {
    if (state.filter === "all") return true;
    const cat = claimCategory(claimId);
    if (state.filter === "direct") return cat === "certified";
    if (state.filter === "divergence") return cat === "divergence";
    if (state.filter === "background") return cat === "background" || cat === "scope";
    return true;
  }

  function claimTone(claimId) {
    const cat = claimCategory(claimId);
    if (cat === "divergence") return "divergence";
    if (cat === "certified") return "direct";
    return "bridge";
  }

  function claimLabel(claimId) {
    const truth = state.data && state.data.truthNodes && state.data.truthNodes[claimId];
    const text = (truth && (truth.text || truth.html)) || claimId;
    const plain = stripHtml(text);
    return plain.length > 92 ? `${plain.slice(0, 90).trimEnd()}…` : plain;
  }

  function defaultLeanFile() {
    if (state.regions && state.regions.defaultLeanFile) return state.regions.defaultLeanFile;
    const files = (state.regions && state.regions.leanFiles) || [];
    const statement = files.find((f) => f.role === "statement");
    return (statement && statement.path) || (files[0] && files[0].path) || "";
  }

  function selectedClaim() {
    return state.selectedClaimId ? state.claimById.get(state.selectedClaimId) : null;
  }

  function selectedBridge() {
    return state.selectedBridgeId ? state.bridgeById.get(state.selectedBridgeId) : null;
  }

  function theoremKeys() {
    if (state.view === "claim") {
      const claim = selectedClaim();
      return (claim && claim.theorem && claim.theorem.decls) || [];
    }
    if (state.view === "bridge") {
      const b = selectedBridge();
      return (b && b.declKeys) || [];
    }
    return [];
  }

  function definedByKeys() {
    if (state.view === "claim") {
      const claim = selectedClaim();
      return (claim && claim.definedBy) || [];
    }
    return [];
  }

  function allRoleKeys() {
    return [...new Set([...theoremKeys(), ...definedByKeys()])];
  }

  function declaration(key) {
    return (state.regions.leanDeclarations || {})[key] || null;
  }

  function claimsForDecl(key) {
    return (state.regions.claims || []).filter((claim) => {
      const theoremDecls = (claim.theorem && claim.theorem.decls) || [];
      return theoremDecls.includes(key) || (claim.definedBy || []).includes(key);
    });
  }

  function activePaperClaimIds() {
    const selected = new Set();
    const related = new Set();

    if (state.view === "claim" && state.selectedClaimId) {
      selected.add(state.selectedClaimId);
      if (state.selectedReqId) {
        const reqMap = (state.regions.requirements || []).find((r) => r.id === state.selectedReqId);
        for (const cid of (reqMap && reqMap.claimIds) || []) {
          if (cid !== state.selectedClaimId) related.add(cid);
        }
      }
    } else if (state.view === "bridge" && state.selectedBridgeId) {
      const b = selectedBridge();
      for (const cid of (b && b.claimIds) || []) selected.add(cid);
    }

    return { selected, related };
  }

  /* --- Lean highlighting & snippets --------------------------------------- */

  function highlightLeanSource(line) {
    const escaped = escapeHtml(line);
    if (/^\s*\/\-/.test(line) || /^\s*\-\-/.test(line) || /^\s*\#/.test(line)) {
      return `<span class="tok-cmt">${escaped}</span>`;
    }
    return escaped.replace(
      /\b(theorem|lemma|def|abbrev|structure|class|instance|inductive|namespace|end|variable|open|noncomputable|protected|public|import|by|sorry)\b/g,
      '<span class="tok-kw">$1</span>'
    );
  }

  function docCommentState(line, inDoc) {
    let i = 0;
    let open = inDoc;
    while (i < line.length) {
      if (!open) {
        const start = line.indexOf("/-", i);
        if (start === -1) return false;
        open = true;
        i = start + 2;
      } else {
        const end = line.indexOf("-/", i);
        if (end === -1) return true;
        open = false;
        i = end + 2;
      }
    }
    return open;
  }

  function markHighlights(html, tokens) {
    let out = html;
    const sorted = [...(tokens || [])].sort((a, b) => b.length - a.length);
    for (const token of sorted) {
      if (!token) continue;
      const safe = escapeHtml(token).replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
      out = out.replace(new RegExp(safe, "g"), `<mark class="sym-hit">${escapeHtml(token)}</mark>`);
    }
    return out;
  }

  async function ensureLeanFile(path) {
    if (state.leanCache.has(path)) return state.leanCache.get(path);
    const resp = await fetch(resolveAssetPath(path));
    if (!resp.ok) throw new Error(`Failed to load ${path}`);
    const text = await resp.text();
    state.leanCache.set(path, text);
    return text;
  }

  async function renderSnippet(key, highlights) {
    const decl = declaration(key);
    if (!decl) return "";
    const text = await ensureLeanFile(decl.file);
    const lines = text.split(/\r?\n/);
    const body = [];
    let inDoc = false;
    for (let n = 1; n < decl.startLine; n += 1) {
      inDoc = docCommentState(lines[n - 1] || "", inDoc);
    }
    for (let n = decl.startLine; n <= decl.endLine; n += 1) {
      const raw = lines[n - 1] || "";
      const startedInDoc = inDoc;
      inDoc = docCommentState(raw, inDoc);
      if (startedInDoc || raw.trim().startsWith("/-") || raw.trim().startsWith("--")) continue;
      if (!raw.trim()) continue;
      body.push(`
        <button type="button" class="snippet-line" data-decl="${escapeHtml(key)}" data-file="${escapeHtml(decl.file)}" data-line="${n}">
          <span class="lean-ln">${n}</span>
          <span class="lean-src">${markHighlights(highlightLeanSource(raw), highlights)}</span>
        </button>
      `);
    }
    const shortFile = decl.file.split("/").pop();
    return `
      <article class="lean-snippet" id="snippet-${escapeHtml(key)}" data-decl="${escapeHtml(key)}">
        <header class="snippet-head">
          <span class="snippet-label">${escapeHtml(decl.label)}</span>
          <span class="snippet-file">${escapeHtml(shortFile)}</span>
          <button type="button" class="quiet-link" data-open-file="${escapeHtml(decl.file)}" data-open-line="${decl.startLine}">Open file</button>
        </header>
        <div class="snippet-body">${body.join("")}</div>
        ${decl.gloss ? `<p class="snippet-gloss">${escapeHtml(decl.gloss)}</p>` : ""}
      </article>
    `;
  }

  /* --- Paper rendering ---------------------------------------------------- */

  function renderPaperHtml() {
    paperHtmlRoot.innerHTML = state.paperHtml;
    paperHtmlRoot.querySelectorAll(".claim[data-claim]").forEach((el) => {
      const claimId = el.dataset.claim;
      const reqIds = state.reqByClaim.get(claimId) || [];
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

  function applyClaimClasses() {
    const { selected, related } = activePaperClaimIds();

    paperHtmlRoot.querySelectorAll(".claim[data-claim]").forEach((el) => {
      const claimId = el.dataset.claim;
      el.classList.toggle("is-selected", selected.has(claimId));
      el.classList.toggle("is-related", related.has(claimId));
      el.classList.toggle("is-hover", state.hoverClaimIds.has(claimId));
      el.classList.toggle("is-dimmed", !matchesFilter(claimId));
      el.classList.remove("tone-direct", "tone-divergence", "tone-bridge");
      el.classList.add(`tone-${claimTone(claimId)}`);
    });
  }

  /* --- Header & Trust drawer ---------------------------------------------- */

  function requirementList() {
    const reqs = [];
    for (const sec of (state.data && state.data.sections) || []) {
      for (const req of sec.requirements || []) reqs.push(req);
    }
    return reqs;
  }

  function reportPassed(report) {
    if (!report) return null;
    if (report.verdict && report.verdict !== "true") return false;
    const claims = report.claims || [];
    if (!claims.length) return report.verdict === "true";
    return claims.every((claim) => claim.value === "true");
  }

  function certificateVerdict() {
    const summary = (state.data && state.data.summary) || {};
    const reqs = requirementList();
    const grounded = Number(summary.truthCertified) || 0;
    const total = Number(summary.totalRequirements) || reqs.length;
    const ungrounded = reqs.filter((req) => !req.truth || req.truth.status !== "certified");
    const corrPassed = Number(summary.correspondencePassed);
    const corrTotal = Number(summary.correspondenceTotal);
    const reasons = [];

    const checkNames = [
      ["truth", "truth.brief"],
      ["lean_statement", "lean_statement.brief"],
      ["correspondence", "correspondence.brief"],
    ];
    for (const [key, label] of checkNames) {
      const passed = reportPassed(state.checkReports[key]);
      if (passed === false) reasons.push(`${label} check failed`);
    }
    if (!total || grounded < total || ungrounded.length) {
      reasons.push(`${grounded}/${total || "?"} claims grounded`);
    }
    if (corrTotal && corrPassed < corrTotal) {
      reasons.push(`correspondence ${corrPassed}/${corrTotal}`);
    }

    const valid = reasons.length === 0 && grounded === total && total > 0;
    return {
      valid,
      grounded,
      total,
      reasons,
      detail: valid ? `${grounded}/${total} claims grounded` : reasons.join(", ") || "certificate checks did not pass",
    };
  }

  function stripLeadingArticle(title) {
    return String(title || "").replace(/^(the|a|an)\s+/i, (article) => article.toLowerCase());
  }

  function upstreamLabel(entry) {
    if (entry && entry.upstreamLabel) return entry.upstreamLabel;
    const url = entry && entry.formalizationUrl;
    if (!url) return "";
    try {
      const parsed = new URL(url);
      const parts = parsed.pathname.split("/").filter(Boolean);
      if (parsed.hostname === "github.com" && parts.length >= 2) return `${parts[0]}/${parts[1]}`;
      return parsed.hostname.replace(/^www\./, "");
    } catch (_err) {
      return "";
    }
  }

  function statementHeading(entry, documentMeta) {
    if (entry && entry.statementHeading) return entry.statementHeading;
    const author = documentMeta.author || "";
    const title = stripLeadingArticle(documentMeta.title || (entry && entry.title) || "");
    if (author && title) return `${author} statement of ${title}`;
    return (entry && (entry.informalGroundTruth || entry.title)) || "informal statement";
  }

  function headingFilterChip(key, count, label, tone) {
    return `<button type="button" class="triage-chip tone-${tone}${state.filter === key ? " is-active" : ""}" data-filter="${key}"><span class="swatch" aria-hidden="true"></span>${count} ${label}</button>`;
  }

  function renderHeader() {
    const verdict = certificateVerdict();
    const entry = state.proofEntry || {};
    const documentMeta = (state.regions && state.regions.document) || {};
    const leanFile = defaultLeanFile();
    const leanLabel =
      ((state.regions && state.regions.leanFiles) || []).find((file) => file.path === leanFile)?.label ||
      leanFile.split("/").pop() ||
      "Lean formalization";
    const informal = statementHeading(entry, documentMeta);
    const upstream = upstreamLabel(entry);
    const pdfHref = documentMeta.pdf ? resolveAssetPath(documentMeta.pdf) : "#";
    const formalizationText = upstream ? `${leanLabel} from ${upstream}` : leanLabel;
    const formalizationPhrase = entry.formalizationUrl
      ? `<a class="heading-link" id="upstream-link" href="${escapeHtml(entry.formalizationUrl)}" target="_blank" rel="noopener" title="${escapeHtml(entry.formalization || formalizationText)}">${escapeHtml(formalizationText)}</a>`
      : `<button type="button" class="heading-link" id="lean-link" title="${escapeHtml(entry.formalization || leanLabel)}">${escapeHtml(leanLabel)}</button>`;
    const statementPhrase = `<a class="heading-link" id="pdf-link" href="${escapeHtml(pdfHref)}" target="_blank" rel="noopener" title="${escapeHtml(entry.informalGroundTruth || informal)}">${escapeHtml(informal)}</a>`;

    topbar.classList.toggle("is-invalid", !verdict.valid);
    topbar.dataset.verdict = verdict.valid ? "valid" : "invalid";

    const claims = (state.regions && state.regions.claims) || [];
    const counts = { direct: 0, divergence: 0, background: 0 };
    for (const claim of claims) {
      const cat = claimCategory(claim.id);
      if (cat === "certified") counts.direct += 1;
      else if (cat === "divergence") counts.divergence += 1;
      else counts.background += 1;
    }

    const filters = `
      <span class="heading-filters" id="triage" role="toolbar" aria-label="Filter paper highlights">
        ${headingFilterChip("divergence", counts.divergence, "divergences", "divergence")}
        <span class="heading-sep" aria-hidden="true">·</span>
        ${headingFilterChip("background", counts.background, "bridge-backed", "bridge")}
        <span class="heading-sep" aria-hidden="true">·</span>
        ${headingFilterChip("direct", counts.direct, "direct", "direct")}
      </span>`;

    if (verdict.valid) {
      pageTitle.innerHTML = `
        <span class="heading-prefix">Certificate for</span>
        ${formalizationPhrase}
        against
        ${statementPhrase}
        <span class="heading-tail">${filters}</span>`;
    } else {
      pageTitle.innerHTML = `
        <span class="heading-verdict is-invalid">Incomplete certificate</span>
        for ${formalizationPhrase}
        against
        ${statementPhrase}:
        <span class="heading-failure">${escapeHtml(verdict.detail)}.</span>
        <span class="heading-tail">${filters}</span>`;
    }

    const trust = (state.regions && state.regions.trustBoundary) || {};
    trustPill.setAttribute("aria-expanded", state.trustOpen ? "true" : "false");
    trustPill.classList.toggle("is-active", state.trustOpen);
    trustDrawer.hidden = !state.trustOpen;
    if (state.trustOpen) {
      const mechStatus = verdict.valid
        ? `<span class="trust-mech-ok">✓ Autoground mechanical checks passed (${escapeHtml(verdict.grounded)}/${escapeHtml(verdict.total)} claims grounded).</span>`
        : `<span class="trust-mech-fail">Mechanical check incomplete: ${escapeHtml(verdict.detail)}.</span>`;
      trustDrawer.innerHTML = `
        <p class="trust-grounded">${mechStatus}</p>
        <p class="trust-summary"><strong>Trust boundary.</strong> ${escapeHtml(trust.summary || "")}</p>
        <ul>${(trust.details || []).map((d) => `<li>${escapeHtml(d)}</li>`).join("")}</ul>
      `;
    }
  }

  /* --- Review status icon helper ------------------------------------------ */

  function statusButtonHtml(type, id, label) {
    const rev = getItemReview(type, id);
    const symbol = rev.status === "checked" ? "✓" : rev.status === "flagged" ? "⚑" : "";
    const title =
      rev.status === "checked"
        ? "Marked checked (click to uncheck)"
        : rev.status === "flagged"
        ? "Flagged for follow-up (click to mark checked)"
        : "Mark as checked";
    return `<button type="button" class="check-box is-${rev.status}" data-toggle-status="${escapeHtml(type)}" data-item-id="${escapeHtml(id)}" aria-label="${escapeHtml(title)} for ${escapeHtml(label)}" title="${escapeHtml(title)}">${symbol}</button>`;
  }

  /* --- Target Lean theorem + reverse check card --------------------------- */

  async function renderTheoremCard() {
    const audit = (state.regions && state.regions.reverseAudit) || {};
    const coverage = audit.paperCoverage || {};
    const leanFile = defaultLeanFile();
    const shortFile = leanFile.split("/").pop() || "Lean";

    // Pick top-level statement declarations from the statement file without overlapping lines
    const candidateKeys = ["bsdQuotient", "WeakBSD", "weakBSD"];
    const theoremKeysToShow = candidateKeys.filter((k) => Boolean(declaration(k)));
    if (!theoremKeysToShow.length) {
      for (const [k, d] of Object.entries((state.regions && state.regions.leanDeclarations) || {})) {
        if (d.file === leanFile) theoremKeysToShow.push(k);
        if (theoremKeysToShow.length >= 2) break;
      }
    }

    let bodyHtml = "";
    if (state.theoremOpen) {
      const snips = [];
      for (const k of theoremKeysToShow) {
        snips.push(await renderSnippet(k, []));
      }
      const clauses = audit.clauses || [];
      bodyHtml = `
        <div class="theorem-card-body">
          ${audit.statement ? `<p class="rhs-note">${escapeHtml(audit.statement)}</p>` : ""}
          ${snips.join("")}
          ${
            clauses.length
              ? `
            <div class="reverse-section">
              <div class="reverse-section-head">
                <h4>Lean → paper reverse check</h4>
                <span>${coverage.mappedClaims || 0}/${coverage.totalClaims || 0} paper claims mapped</span>
              </div>
              <div class="reverse-list">
                ${clauses
                  .map((clause) => {
                    const firstCid = (clause.claimIds || [])[0] || "";
                    const isHyp = clause.kind === "hypothesis" || clause.kind === "quantifier";
                    return `
                      <button type="button" class="reverse-row${isHyp ? " is-hyp" : ""}" data-open-claim="${escapeHtml(firstCid)}" data-hover-claims="${escapeHtml((clause.claimIds || []).join(","))}">
                        <span class="reverse-kind">${escapeHtml(clause.kind)}</span>
                        <code class="reverse-code">${escapeHtml(clause.lean)}</code>
                        <span class="reverse-note">${escapeHtml(clause.note || "")}</span>
                      </button>
                    `;
                  })
                  .join("")}
              </div>
            </div>
          `
              : ""
          }
        </div>
      `;
    }

    return `
      <section class="theorem-card${state.theoremOpen ? " is-open" : ""}">
        <div class="theorem-card-head">
          <button type="button" class="theorem-card-toggle" id="toggle-theorem-card" aria-expanded="${state.theoremOpen ? "true" : "false"}">
            <span class="chev" aria-hidden="true">${state.theoremOpen ? "▾" : "▸"}</span>
            <span class="theorem-card-title">Target Lean statement</span>
            <span class="theorem-card-meta">${escapeHtml(shortFile)} · ${(audit.clauses || []).length} Lean clauses → ${coverage.mappedClaims || 0}/${coverage.totalClaims || 0} claims</span>
          </button>
          <button type="button" class="quiet-link" data-open-file="${escapeHtml(leanFile)}" data-open-line="1">Open file</button>
        </div>
        ${bodyHtml}
      </section>
    `;
  }

  /* --- Master Checklist View ---------------------------------------------- */

  async function renderChecklistView() {
    const stats = priorityStats();
    const pct = stats.total ? Math.round((stats.checked / stats.total) * 100) : 0;
    const claims = (state.regions && state.regions.claims) || [];

    const divClaims = claims.filter((c) => claimCategory(c.id) === "divergence");
    const directClaims = claims.filter((c) => claimCategory(c.id) === "certified");
    const outOfScope = (state.data && state.data.outOfScope) || [];
    const reverseClauses = ((state.regions && state.regions.reverseAudit && state.regions.reverseAudit.clauses) || []).filter(
      (c) => c.kind === "hypothesis" || c.kind === "quantifier"
    );

    const bridgeCounts = { all: state.bridgeList.length, classical: 0, analytic: 0, definition: 0 };
    for (const b of state.bridgeList) {
      if (bridgeCounts[b.kind] != null) bridgeCounts[b.kind] += 1;
    }
    const visibleBridges =
      state.bridgeClassFilter === "all"
        ? state.bridgeList
        : state.bridgeList.filter((b) => b.kind === state.bridgeClassFilter);

    const theoremCardHtml = await renderTheoremCard();

    const divRowsHtml = divClaims
      .map((c) => {
        const reqId = primaryReqForClaim(c.id);
        const req = reqId ? state.reqById.get(reqId) : null;
        const rev = getItemReview("claim", c.id);
        const title = req ? humanizeId(req.id) : c.id;
        const summary = (req && req.lean && req.lean.note) || claimLabel(c.id);
        return `
          <div class="check-row is-${rev.status} tone-divergence" data-hover-claims="${escapeHtml(c.id)}">
            ${statusButtonHtml("claim", c.id, title)}
            <button type="button" class="check-row-main" data-open-claim="${escapeHtml(c.id)}">
              <div class="check-row-top">
                ${req ? `<span class="row-num">#${escapeHtml(req.number)}</span>` : ""}
                <span class="row-title">${escapeHtml(title)}</span>
                ${rev.status === "flagged" ? `<span class="flag-badge">⚑ Flagged</span>` : ""}
              </div>
              <p class="row-sub">${escapeHtml(summary)}</p>
              ${rev.note ? `<p class="row-user-note">Note: ${escapeHtml(rev.note)}</p>` : ""}
            </button>
            <span class="row-arrow" aria-hidden="true">→</span>
          </div>
        `;
      })
      .join("");

    const bridgeRowsHtml = visibleBridges
      .map((b) => {
        const rev = getItemReview("bridge", b.id);
        const nClaims = b.claimIds.length;
        return `
          <div class="check-row is-${rev.status} tone-bridge" data-hover-claims="${escapeHtml(b.claimIds.join(","))}">
            ${statusButtonHtml("bridge", b.id, b.title)}
            <button type="button" class="check-row-main" data-open-bridge="${escapeHtml(b.id)}">
              <div class="check-row-top">
                <span class="kind-tag kind-tag--${escapeHtml(b.kind)}">${escapeHtml(b.shortKind)}</span>
                <span class="row-title">${escapeHtml(b.title)}</span>
                <span class="row-count">${nClaims} ${nClaims === 1 ? "claim" : "claims"}</span>
                ${rev.status === "flagged" ? `<span class="flag-badge">⚑ Flagged</span>` : ""}
              </div>
              <p class="row-sub row-sub--clamp">${b.html}</p>
              ${rev.note ? `<p class="row-user-note">Note: ${escapeHtml(rev.note)}</p>` : ""}
            </button>
            <span class="row-arrow" aria-hidden="true">→</span>
          </div>
        `;
      })
      .join("");

    const scopeItemsHtml = [
      ...reverseClauses.map(
        (cl) => `
          <button type="button" class="scope-row" data-open-claim="${escapeHtml((cl.claimIds || [])[0] || "")}" data-hover-claims="${escapeHtml((cl.claimIds || []).join(","))}">
            <div class="scope-row-top">
              <span class="kind-tag kind-tag--hyp">Lean ${escapeHtml(cl.kind)}</span>
              <code class="scope-code">${escapeHtml(cl.lean)}</code>
            </div>
            <p class="row-sub">${escapeHtml(cl.note || "")}</p>
          </button>
        `
      ),
      ...outOfScope.map(
        (item) => `
          <div class="scope-row scope-row--static">
            <div class="scope-row-top">
              <span class="kind-tag kind-tag--oos">Out of scope</span>
              <span class="row-title">${escapeHtml(humanizeId(item.id))}</span>
            </div>
            <p class="row-sub">${escapeHtml(item.note || "")}</p>
          </div>
        `
      ),
    ].join("");

    const directRowsHtml = state.directOpen
      ? directClaims
          .map((c) => {
            const reqId = primaryReqForClaim(c.id);
            const req = reqId ? state.reqById.get(reqId) : null;
            const rev = getItemReview("claim", c.id);
            const title = req ? humanizeId(req.id) : c.id;
            return `
              <div class="check-row is-${rev.status} tone-direct" data-hover-claims="${escapeHtml(c.id)}">
                ${statusButtonHtml("claim", c.id, title)}
                <button type="button" class="check-row-main" data-open-claim="${escapeHtml(c.id)}">
                  <div class="check-row-top">
                    ${req ? `<span class="row-num">#${escapeHtml(req.number)}</span>` : ""}
                    <span class="row-title">${escapeHtml(title)}</span>
                    ${rev.status === "flagged" ? `<span class="flag-badge">⚑ Flagged</span>` : ""}
                  </div>
                  <p class="row-sub row-sub--clamp">${escapeHtml(claimLabel(c.id))}</p>
                  ${rev.note ? `<p class="row-user-note">Note: ${escapeHtml(rev.note)}</p>` : ""}
                </button>
                <span class="row-arrow" aria-hidden="true">→</span>
              </div>
            `;
          })
          .join("")
      : "";

    const directCheckedCount = directClaims.filter((c) => getItemReview("claim", c.id).status === "checked").length;

    inspector.innerHTML = `
      <div class="audit-bar">
        <div class="audit-bar-row">
          <div class="audit-bar-meta">
            <h2 class="audit-title">Audit checklist</h2>
            <p class="audit-progress-text">
              <strong>${stats.checked}/${stats.total}</strong> priority items checked
              ${stats.flagged ? `<span class="audit-flagged-pill">· ${stats.flagged} flagged</span>` : ""}
            </p>
          </div>
          <div class="audit-bar-actions">
            <button type="button" class="action-btn" id="copy-review-btn">Copy review notes</button>
            ${hasAnyCustomReview() ? `<button type="button" class="quiet-link" id="reset-review-btn">Reset</button>` : ""}
          </div>
        </div>
        <div class="audit-progress-track" aria-hidden="true">
          <div class="audit-progress-fill" style="width: ${pct}%"></div>
        </div>
      </div>

      <div class="checklist-body">
        ${theoremCardHtml}

        <section class="check-section check-section--divergence" id="section-divergences">
          <header class="check-section-head">
            <div>
              <h3><span class="swatch swatch--divergence" aria-hidden="true"></span>Literal divergences <span class="sec-count">${divClaims.length}</span></h3>
              <p class="check-section-desc">Places where the Lean statement literally differs from the paper. Check whether each difference is benign.</p>
            </div>
          </header>
          <div class="check-list">${divRowsHtml || `<p class="rhs-note">No literal divergences recorded.</p>`}</div>
        </section>

        <section class="check-section check-section--bridge" id="section-bridges">
          <header class="check-section-head">
            <div>
              <h3><span class="swatch swatch--bridge" aria-hidden="true"></span>Assumed bridges <span class="sec-count">${state.bridgeList.length}</span></h3>
              <p class="check-section-desc">Unproved mathematical facts linking Lean's definitions to the paper. If a bridge is wrong, the checker won't catch it.</p>
            </div>
          </header>
          <div class="bridge-filter-bar" role="toolbar" aria-label="Filter bridges by kind">
            ${[
              ["all", `All (${bridgeCounts.all})`],
              ["classical", `Classical (${bridgeCounts.classical})`],
              ["analytic", `Analytic (${bridgeCounts.analytic})`],
              ["definition", `Definition (${bridgeCounts.definition})`],
            ]
              .map(
                ([k, label]) =>
                  `<button type="button" class="sub-chip${state.bridgeClassFilter === k ? " is-active" : ""}" data-bridge-filter="${k}">${label}</button>`
              )
              .join("")}
          </div>
          <div class="check-list">${bridgeRowsHtml}</div>
        </section>

        ${
          scopeItemsHtml
            ? `
          <section class="check-section check-section--scope" id="section-scope">
            <button type="button" class="check-section-toggle" id="toggle-scope" aria-expanded="${state.scopeOpen ? "true" : "false"}">
              <span class="chev" aria-hidden="true">${state.scopeOpen ? "▾" : "▸"}</span>
              <span>Lean hypotheses &amp; out of scope <span class="sec-count">${reverseClauses.length + outOfScope.length}</span></span>
            </button>
            ${state.scopeOpen ? `<div class="scope-list">${scopeItemsHtml}</div>` : ""}
          </section>
        `
            : ""
        }

        <section class="check-section check-section--direct" id="section-direct">
          <button type="button" class="check-section-toggle" id="toggle-direct" aria-expanded="${state.directOpen ? "true" : "false"}">
            <span class="chev" aria-hidden="true">${state.directOpen ? "▾" : "▸"}</span>
            <span><span class="swatch swatch--direct" aria-hidden="true"></span>Direct correspondences <span class="sec-count">${directCheckedCount}/${directClaims.length} pre-checked</span></span>
          </button>
          ${
            state.directOpen
              ? `<p class="check-section-desc">Pre-checked matches grounded directly in the Lean formalization. Click any item to spot-check or flag.</p><div class="check-list">${directRowsHtml}</div>`
              : ""
          }
        </section>
      </div>
    `;

    typesetMath(inspector);
  }

  /* --- Detail View sticky bar & note editor ------------------------------- */

  function nextPriorityTarget(currentType, currentId, direction) {
    const list = state.priorityItems;
    if (!list.length) return null;
    const curKey = itemKey(currentType, currentId);
    const curIdx = list.findIndex((x) => x.key === curKey);

    if (direction === "next-unreviewed") {
      const start = curIdx === -1 ? 0 : (curIdx + 1) % list.length;
      for (let offset = 0; offset < list.length; offset += 1) {
        const candidate = list[(start + offset) % list.length];
        if (candidate.key === curKey) continue;
        if (getItemReview(candidate.type, candidate.id).status === "unchecked") return candidate;
      }
      // Fallback: next item in list
      return list[(curIdx + 1) % list.length];
    }

    if (direction === "prev") {
      if (curIdx <= 0) return list[list.length - 1];
      return list[curIdx - 1];
    }
    return list[(curIdx + 1) % list.length];
  }

  function renderDetailBar(type, id) {
    const rev = getItemReview(type, id);
    const stats = priorityStats();
    const nextLabel = stats.remaining > 0 ? "Next unreviewed →" : "Next item →";
    const showNoteBox = state.noteOpen || rev.status === "flagged" || Boolean(rev.note && rev.note.trim());

    return `
      <div class="detail-bar">
        <button type="button" class="back-btn" id="back-to-checklist">← Checklist</button>
        <div class="detail-bar-controls">
          <button type="button" class="review-btn review-btn--check${rev.status === "checked" ? " is-active" : ""}" id="detail-mark-checked" title="Mark as checked">
            ✓ ${rev.status === "checked" ? "Checked" : "Looks good"}
          </button>
          <button type="button" class="review-btn review-btn--flag${rev.status === "flagged" ? " is-active" : ""}" id="detail-mark-flagged" title="Flag for follow-up">
            ⚑ ${rev.status === "flagged" ? "Flagged" : "Flag"}
          </button>
          ${
            !showNoteBox
              ? `<button type="button" class="quiet-link detail-note-btn" id="detail-open-note">+ Note</button>`
              : ""
          }
          <span class="topbar-rule" aria-hidden="true"></span>
          <button type="button" class="next-btn" id="detail-next-btn">${nextLabel}</button>
        </div>
      </div>
      ${
        showNoteBox
          ? `
        <div class="review-note-box${rev.status === "flagged" ? " is-flagged" : ""}">
          <label class="review-note-label" for="detail-note-input">Reviewer note <span>(saved locally · included in Copy review notes)</span></label>
          <textarea id="detail-note-input" class="review-note-input" rows="2" placeholder="What looks off or needs a closer check?">${escapeHtml(rev.note)}</textarea>
        </div>
      `
          : ""
      }
    `;
  }

  /* --- Claim Detail View -------------------------------------------------- */

  async function renderClaimDetailView() {
    const claimId = state.selectedClaimId;
    const claim = selectedClaim();
    if (!claim) {
      state.view = "checklist";
      await renderChecklistView();
      return;
    }

    const truth = (state.data.truthNodes || {})[claimId];
    const reqId = state.selectedReqId || primaryReqForClaim(claimId);
    const req = reqId ? state.reqById.get(reqId) : null;
    const relatedReqs = (state.reqByClaim.get(claimId) || [])
      .map((id) => state.reqById.get(id))
      .filter(Boolean);
    const cat = (req && req.lean && req.lean.category) || claimCategory(claimId);
    const theorem = claim.theorem || {};
    const highlights = theorem.highlight || [];

    const theoremSnips = [];
    for (const key of theorem.decls || []) {
      theoremSnips.push(await renderSnippet(key, highlights));
    }
    const definedSnips = [];
    for (const key of claim.definedBy || []) {
      definedSnips.push(await renderSnippet(key, []));
    }

    // Gather bridges referenced by this claim (or its primary requirement)
    const claimBridgeIds = [...(claim.bridges || [])];
    if (!claimBridgeIds.length && req && req.lean && req.lean.bridges) {
      for (const bid of req.lean.bridges) {
        if (!claimBridgeIds.includes(bid)) claimBridgeIds.push(bid);
      }
    }

    const bridgeHtml = claimBridgeIds
      .map((bid) => {
        const b = state.bridgeById.get(bid);
        const rev = getItemReview("bridge", bid);
        const statusMark =
          rev.status === "checked"
            ? `<span class="mini-status is-checked">✓ checked</span>`
            : rev.status === "flagged"
            ? `<span class="mini-status is-flagged">⚑ flagged</span>`
            : `<span class="mini-status is-unchecked">unreviewed</span>`;
        return `
          <button type="button" class="bridge-card bridge-card--link bridge-card--${escapeHtml((b && b.kind) || "classical")}" data-open-bridge="${escapeHtml(bid)}">
            <div class="bridge-id">
              <span class="bridge-class">${escapeHtml((b && b.kindLabel) || "Bridge")}</span>
              ${statusMark}
              <span class="bridge-jump">Inspect bridge →</span>
            </div>
            <div class="bridge-text">${b ? b.html : escapeHtml(bid)}</div>
          </button>
        `;
      })
      .join("");

    const toneClass =
      cat === "divergence"
        ? "inspector-status--div"
        : cat === "certified"
        ? "inspector-status--ok"
        : "inspector-status--bridge";

    inspector.innerHTML = `
      ${renderDetailBar("claim", claimId)}
      <div class="detail-body">
        <div class="inspector-kicker" title="${escapeHtml(claimId)}">
          ${req ? `<span class="inspector-num">#${escapeHtml(req.number)}</span>` : ""}
          <span class="inspector-status ${toneClass}">${escapeHtml(categoryLabel(cat))}</span>
        </div>
        <p class="inspector-claim">${truth ? truth.html : escapeHtml(claimLabel(claimId))}</p>

        ${
          req && req.lean && req.lean.note
            ? `<div class="inspector-note inspector-note--${cat === "divergence" ? "divergence" : "bridge"}">${escapeHtml(req.lean.note)}</div>`
            : ""
        }

        <section class="rhs-block rhs-block--theorem">
          <div class="rhs-block-head">
            <h3>In theorem</h3>
            <span>${escapeHtml(defaultLeanFile().split("/").pop())}</span>
          </div>
          ${theorem.note ? `<p class="rhs-note">${escapeHtml(theorem.note)}</p>` : ""}
          ${theoremSnips.join("")}
        </section>

        ${
          definedSnips.length
            ? `
          <section class="rhs-block rhs-block--defined">
            <div class="rhs-block-head">
              <h3>Defined by</h3>
              <span>Mathlib</span>
            </div>
            ${definedSnips.join("")}
          </section>
        `
            : ""
        }

        <section class="rhs-block rhs-block--bridge">
          <div class="rhs-block-head">
            <h3>Contract &amp; Bridges</h3>
            <span>correspondence.brief</span>
          </div>
          ${
            req
              ? `<p class="inspector-contract"><strong>Contract #${escapeHtml(req.number)}.</strong> ${escapeHtml(req.latex || req.text)}</p>`
              : ""
          }
          ${
            relatedReqs.length > 1
              ? `<div class="req-pills">${relatedReqs
                  .map(
                    (r) =>
                      `<button type="button" class="pill${r.id === reqId ? " is-active" : ""}" data-req="${escapeHtml(r.id)}">#${escapeHtml(r.number)}</button>`
                  )
                  .join("")}</div>`
              : ""
          }
          ${claim.bridgeNote ? `<p class="rhs-note">${escapeHtml(claim.bridgeNote)}</p>` : ""}
          ${bridgeHtml}
          <button type="button" class="quiet-link" id="toggle-full-file">${
            state.fullFileOpen ? "Hide full file" : "Open full Lean file"
          }</button>
        </section>
      </div>
    `;
    typesetMath(inspector);
  }

  /* --- Bridge Detail View ------------------------------------------------- */

  async function renderBridgeDetailView() {
    const b = selectedBridge();
    if (!b) {
      state.view = "checklist";
      await renderChecklistView();
      return;
    }

    const affectedClaimsHtml = b.claimIds
      .map((cid) => {
        const reqId = primaryReqForClaim(cid);
        const req = reqId ? state.reqById.get(reqId) : null;
        const tone = claimTone(cid);
        return `
          <button type="button" class="affected-claim" data-open-claim="${escapeHtml(cid)}" data-hover-claims="${escapeHtml(cid)}">
            <span class="swatch swatch--${tone}" aria-hidden="true"></span>
            ${req ? `<span class="row-num">#${escapeHtml(req.number)}</span>` : ""}
            <span class="affected-claim-text">${escapeHtml(claimLabel(cid))}</span>
            <span class="row-arrow" aria-hidden="true">→</span>
          </button>
        `;
      })
      .join("");

    // Render deduplicated Lean snippets from affected claims (prioritize statement file first, cap to keep scannable)
    const statementFile = defaultLeanFile();
    const sortedDecls = [...b.declKeys].sort((ka, kb) => {
      const da = declaration(ka);
      const db = declaration(kb);
      const sa = da && da.file === statementFile ? 0 : 1;
      const sb = db && db.file === statementFile ? 0 : 1;
      return sa - sb;
    });
    const declSnips = [];
    for (const key of sortedDecls.slice(0, 6)) {
      declSnips.push(await renderSnippet(key, []));
    }

    inspector.innerHTML = `
      ${renderDetailBar("bridge", b.id)}
      <div class="detail-body">
        <div class="inspector-kicker">
          <span class="kind-tag kind-tag--${escapeHtml(b.kind)}">${escapeHtml(b.kindLabel)}</span>
          <span class="bridge-mono-id">${escapeHtml(b.id)}</span>
        </div>
        <h2 class="bridge-detail-title">${escapeHtml(b.title)}</h2>
        <div class="bridge-statement-box bridge-card--${escapeHtml(b.kind)}">
          ${b.html}
        </div>
        <p class="rhs-note">This assumption is taken as given by <code>autoground</code> (from <code>waivers.brief</code>). Verify that the statement above is mathematically true and accurately matches the Lean definitions below.</p>

        <section class="rhs-block">
          <div class="rhs-block-head">
            <h3>Paper claims relying on this bridge</h3>
            <span>${b.claimIds.length} ${b.claimIds.length === 1 ? "claim" : "claims"}</span>
          </div>
          <div class="affected-claims-list">
            ${affectedClaimsHtml || `<p class="rhs-note">Referenced as a supporting lemma bridge in <code>lean_statement.brief</code>.</p>`}
          </div>
        </section>

        ${
          declSnips.length
            ? `
          <section class="rhs-block">
            <div class="rhs-block-head">
              <h3>Relevant Lean definitions</h3>
              <span>${sortedDecls.length > 6 ? `showing 6 of ${sortedDecls.length}` : `${sortedDecls.length}`}</span>
            </div>
            ${declSnips.join("")}
            <button type="button" class="quiet-link" id="toggle-full-file">${
              state.fullFileOpen ? "Hide full file" : "Open full Lean file"
            }</button>
          </section>
        `
            : ""
        }
      </div>
    `;
    typesetMath(inspector);
  }

  /* --- Main RHS router ---------------------------------------------------- */

  async function renderRhs() {
    if (state.view === "claim") {
      await renderClaimDetailView();
    } else if (state.view === "bridge") {
      await renderBridgeDetailView();
    } else {
      await renderChecklistView();
    }
  }

  /* --- Full Lean file viewer ---------------------------------------------- */

  function renderFileTabs() {
    const files = state.regions.leanFiles || [];
    const hitFiles = new Set(
      allRoleKeys()
        .map((key) => declaration(key))
        .filter(Boolean)
        .map((d) => d.file)
    );
    fileTabs.innerHTML = files
      .map((f) => {
        const active = f.path === state.activeFile ? " is-active" : "";
        const hit = hitFiles.has(f.path) ? " has-hit" : "";
        return `<button type="button" class="file-tab${active}${hit}" data-file="${escapeHtml(f.path)}" role="tab">${escapeHtml(f.label)}</button>`;
      })
      .join("");
  }

  async function renderLean() {
    fullFile.hidden = !state.fullFileOpen;
    if (!state.fullFileOpen) return;

    const path = state.activeFile || defaultLeanFile();
    state.activeFile = path;
    renderFileTabs();
    let text;
    try {
      text = await ensureLeanFile(path);
    } catch (err) {
      leanCode.innerHTML = `<div class="load-error">${escapeHtml(err.message)}</div>`;
      return;
    }

    const hitLines = new Set();
    for (const key of allRoleKeys()) {
      const decl = declaration(key);
      if (!decl || decl.file !== path) continue;
      for (let n = decl.startLine; n <= decl.endLine; n += 1) hitLines.add(n);
    }

    leanCode.innerHTML = text
      .split(/\r?\n/)
      .map((line, idx) => {
        const n = idx + 1;
        const hit = hitLines.has(n);
        return `<div class="lean-line${hit ? " is-hit" : ""}${hit && state.view !== "checklist" ? " is-selected" : ""}" data-line="${n}" data-file="${escapeHtml(path)}"><span class="lean-ln">${n}</span><span class="lean-src">${highlightLeanSource(line)}</span></div>`;
      })
      .join("");

    const firstHit = [...hitLines][0];
    if (firstHit) {
      const lineEl = leanCode.querySelector(`.lean-line[data-line="${firstHit}"]`);
      if (lineEl) scrollChildInto(leanScroll, lineEl);
    } else {
      leanScroll.scrollTo({ top: 0 });
    }
  }

  /* --- Scrolling & Navigation --------------------------------------------- */

  function scrollChildInto(container, el) {
    if (!container || !el) return;
    const c = container.getBoundingClientRect();
    const e = el.getBoundingClientRect();
    const top = container.scrollTop + (e.top - c.top) - container.clientHeight / 2 + e.height / 2;
    container.scrollTop = Math.max(0, top);
  }

  function scrollPaperToClaim(claimId) {
    if (!claimId) return;
    const htmlEl = paperHtmlRoot.querySelector(`#claim-${CSS.escape(claimId)}`);
    if (htmlEl) scrollChildInto(paperScroll, htmlEl);
  }

  async function openChecklist(opts = {}) {
    state.view = "checklist";
    state.selectedClaimId = null;
    state.selectedBridgeId = null;
    state.selectedReqId = null;
    state.noteOpen = false;
    state.hoverClaimIds.clear();

    applyClaimClasses();
    renderHeader();
    await renderRhs();
    await renderLean();
    requestAnimationFrame(() => {
      rhsStack.scrollTop = opts.scrollTop != null ? opts.scrollTop : state.checklistScrollTop;
    });
    if (!opts.skipUrl) updateUrl("", Boolean(opts.push));
  }

  async function selectClaim(claimId, opts = {}) {
    if (!state.claimById.has(claimId)) return;
    if (state.view === "checklist") state.checklistScrollTop = rhsStack.scrollTop;
    state.view = "claim";
    state.selectedClaimId = claimId;
    state.selectedBridgeId = null;
    state.noteOpen = false;
    state.hoverClaimIds.clear();

    if (opts.reqId && (state.reqByClaim.get(claimId) || []).includes(opts.reqId)) {
      state.selectedReqId = opts.reqId;
    } else if (!opts.keepReq) {
      state.selectedReqId = primaryReqForClaim(claimId);
    }

    applyClaimClasses();
    renderHeader();
    await renderRhs();
    await renderLean();
    rhsStack.scrollTop = 0;

    if (opts.scrollPaper) {
      requestAnimationFrame(() => scrollPaperToClaim(claimId));
    }
    if (!opts.skipUrl) updateUrl(claimId, Boolean(opts.push));
  }

  async function selectBridge(bridgeId, opts = {}) {
    if (!state.bridgeById.has(bridgeId)) return;
    if (state.view === "checklist") state.checklistScrollTop = rhsStack.scrollTop;
    state.view = "bridge";
    state.selectedBridgeId = bridgeId;
    state.selectedClaimId = null;
    state.selectedReqId = null;
    state.noteOpen = false;
    state.hoverClaimIds.clear();

    applyClaimClasses();
    renderHeader();
    await renderRhs();
    await renderLean();
    rhsStack.scrollTop = 0;

    const b = selectedBridge();
    if (opts.scrollPaper && b && b.claimIds.length) {
      requestAnimationFrame(() => scrollPaperToClaim(b.claimIds[0]));
    }
    if (!opts.skipUrl) updateUrl(`bridge:${bridgeId}`, Boolean(opts.push));
  }

  async function openFullFile(file, line) {
    state.fullFileOpen = true;
    if (file) state.activeFile = file;
    await renderRhs();
    await renderLean();
    if (line) {
      const lineEl = leanCode.querySelector(`.lean-line[data-line="${line}"]`);
      if (lineEl) scrollChildInto(leanScroll, lineEl);
    }
    fullFile.scrollIntoView({ block: "nearest" });
  }

  /* --- Copy review notes (Markdown export) -------------------------------- */

  function describeItem(type, id) {
    if (type === "bridge") {
      const b = state.bridgeById.get(id);
      return {
        tag: `Bridge · ${(b && b.shortKind) || "Bridge"}`,
        title: (b && b.title) || id,
        code: id,
        summary: (b && b.text) || "",
      };
    }
    const reqId = primaryReqForClaim(id);
    const req = reqId ? state.reqById.get(reqId) : null;
    const cat = claimCategory(id);
    const tag =
      cat === "divergence"
        ? "Divergence"
        : cat === "certified"
        ? "Direct match"
        : "Bridge-backed claim";
    return {
      tag: req ? `${tag} · #${req.number}` : tag,
      title: req ? humanizeId(req.id) : id,
      code: id,
      summary: (req && req.lean && req.lean.note) || claimLabel(id),
    };
  }

  function buildReviewMarkdown() {
    const entry = state.proofEntry || {};
    const title = entry.title || entry.shortTitle || "Certificate";
    const stats = priorityStats();
    const lines = [
      `# Certificate Review: ${title}`,
      entry.formalization ? `**Formalization:** ${entry.formalization}` : "",
      `**Progress:** ${stats.checked}/${stats.total} priority items checked · ${stats.flagged} flagged`,
      "",
    ].filter((l) => l !== "");

    // Collect flagged & noted across ALL items (priority + direct + background claims)
    const allItems = [
      ...state.priorityItems,
      ...(state.regions.claims || [])
        .filter((c) => claimCategory(c.id) !== "divergence")
        .map((c) => ({ type: "claim", id: c.id, key: itemKey("claim", c.id) })),
    ];

    const flagged = [];
    const notedOther = [];
    for (const item of allItems) {
      const rev = getItemReview(item.type, item.id);
      if (rev.status === "flagged") flagged.push({ item, rev });
      else if (rev.note && rev.note.trim()) notedOther.push({ item, rev });
    }

    if (flagged.length) {
      lines.push("## Flagged items", "");
      for (const { item, rev } of flagged) {
        const desc = describeItem(item.type, item.id);
        lines.push(`- **[${desc.tag}] ${desc.title}** (\`${desc.code}\`)`);
        if (rev.note && rev.note.trim()) {
          lines.push(`  > ${rev.note.trim().replace(/\n+/g, "\n  > ")}`);
        } else if (desc.summary) {
          lines.push(`  > ${desc.summary.slice(0, 180)}`);
        }
      }
      lines.push("");
    }

    if (notedOther.length) {
      lines.push("## Notes", "");
      for (const { item, rev } of notedOther) {
        const desc = describeItem(item.type, item.id);
        lines.push(`- **[${desc.tag}] ${desc.title}** (\`${desc.code}\`)`);
        lines.push(`  > ${rev.note.trim().replace(/\n+/g, "\n  > ")}`);
      }
      lines.push("");
    }

    const checkedPriority = state.priorityItems.filter(
      (i) => getItemReview(i.type, i.id).status === "checked"
    );
    if (checkedPriority.length) {
      lines.push(`## Checked priority items (${checkedPriority.length}/${stats.total})`, "");
      for (const item of checkedPriority) {
        const desc = describeItem(item.type, item.id);
        lines.push(`- [x] [${desc.tag}] ${desc.title} (\`${desc.code}\`)`);
      }
      lines.push("");
    }

    const remainingPriority = state.priorityItems.filter(
      (i) => getItemReview(i.type, i.id).status === "unchecked"
    );
    if (remainingPriority.length) {
      lines.push(`## Unreviewed priority items (${remainingPriority.length}/${stats.total})`, "");
      for (const item of remainingPriority) {
        const desc = describeItem(item.type, item.id);
        lines.push(`- [ ] [${desc.tag}] ${desc.title} (\`${desc.code}\`)`);
      }
      lines.push("");
    }

    return lines.join("\n").trim() + "\n";
  }

  async function copyReviewNotes(btn) {
    const md = buildReviewMarkdown();
    let copied = false;
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        await navigator.clipboard.writeText(md);
        copied = true;
      }
    } catch (_e) {}

    if (!copied) {
      const ta = document.createElement("textarea");
      ta.value = md;
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      try {
        copied = document.execCommand("copy");
      } catch (_e) {}
      document.body.removeChild(ta);
    }

    if (btn) {
      btn.textContent = copied ? "Copied Markdown ✓" : "Copy failed";
      btn.classList.toggle("is-copied", copied);
      window.clearTimeout(state.copyFeedbackTimer);
      state.copyFeedbackTimer = window.setTimeout(() => {
        btn.textContent = "Copy review notes";
        btn.classList.remove("is-copied");
      }, 2200);
    }
  }

  /* --- Loading & Boot ----------------------------------------------------- */

  function selectProofEntry() {
    const proofs = (state.manifest && state.manifest.proofs) || [];
    const requested = requestedProofId();
    if (requested) {
      const match = proofs.find((proof) => proof.id === requested);
      if (match) return match;
      throw new Error(`Unknown proof "${requested}"`);
    }
    const fallbackId = state.manifest && state.manifest.defaultProof;
    return proofs.find((proof) => proof.id === fallbackId) || proofs[0];
  }

  async function loadCheckReports(base) {
    const names = ["truth", "lean_statement", "correspondence"];
    const reports = {};
    await Promise.all(
      names.map(async (name) => {
        try {
          const resp = await fetch(siteUrl(`${base}/check_results/${name}.json`));
          if (!resp.ok) return;
          reports[name] = await resp.json();
        } catch (_err) {}
      })
    );
    state.checkReports = reports;
  }

  async function loadProof() {
    const entry = selectProofEntry();
    if (!entry) throw new Error("No proof is registered in the manifest");
    state.proofEntry = entry;
    loadReviewState();

    const base = entry.basePath;
    const [dataResp, regionsResp, paperResp] = await Promise.all([
      fetch(siteUrl(entry.dataPath)),
      fetch(siteUrl(`${base}/paper_regions.json`)),
      fetch(siteUrl(`${base}/paper.html`)),
    ]);
    if (!dataResp.ok) throw new Error(`Failed to load ${entry.dataPath}`);
    if (!regionsResp.ok) throw new Error(`Failed to load ${base}/paper_regions.json`);
    if (!paperResp.ok) throw new Error(`Failed to load ${base}/paper.html`);

    state.data = await dataResp.json();
    state.regions = await regionsResp.json();
    state.paperHtml = await paperResp.text();
    state.activeFile = defaultLeanFile();
    indexData();

    const meta = state.data.meta || {};
    document.title = meta.documentTitle || "autoground math";
    pageTitle.textContent = meta.title || entry.title;
    await loadCheckReports(base);

    renderPaperHtml();
    applyClaimClasses();
    renderHeader();

    const target = getUrlTarget();
    if (target && target.view === "bridge" && state.bridgeById.has(target.id)) {
      await selectBridge(target.id, { scrollPaper: true, skipUrl: true });
    } else if (target && target.view === "claim" && state.claimById.has(target.id)) {
      await selectClaim(target.id, { scrollPaper: true, skipUrl: true });
    } else {
      await openChecklist({ skipUrl: true, scrollTop: 0 });
    }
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

  /* --- Events ------------------------------------------------------------- */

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
      const next = id ? new Set([id]) : new Set();
      if (next.size === state.hoverClaimIds.size && (!id || state.hoverClaimIds.has(id))) return;
      state.hoverClaimIds = next;
      applyClaimClasses();
    });
    root.addEventListener("mouseleave", () => {
      if (!state.hoverClaimIds.size) return;
      state.hoverClaimIds.clear();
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

  trustPill.addEventListener("click", () => {
    state.trustOpen = !state.trustOpen;
    renderHeader();
  });

  pageTitle.addEventListener("click", async (e) => {
    if (e.target.closest("#lean-link")) {
      await openFullFile(defaultLeanFile());
      return;
    }
    const btn = e.target.closest("[data-filter]");
    if (!btn) return;
    const nextFilter = state.filter === btn.dataset.filter ? "all" : btn.dataset.filter;
    state.filter = nextFilter;
    renderHeader();
    applyClaimClasses();

    // If in checklist view, scroll smoothly to the matching section
    if (state.view === "checklist" && state.filter !== "all") {
      if (state.filter === "direct" && !state.directOpen) {
        state.directOpen = true;
        await renderChecklistView();
      }
      const secId =
        state.filter === "divergence"
          ? "section-divergences"
          : state.filter === "background"
          ? "section-bridges"
          : "section-direct";
      const secEl = document.getElementById(secId);
      if (secEl) secEl.scrollIntoView({ behavior: "smooth", block: "start" });
    }

    const first = ((state.regions && state.regions.claims) || []).find((c) => matchesFilter(c.id));
    if (first && state.filter !== "all") {
      scrollPaperToClaim(first.id);
    }
  });

  fileTabs.addEventListener("click", async (e) => {
    const btn = e.target.closest(".file-tab");
    if (!btn) return;
    state.activeFile = btn.dataset.file;
    await renderLean();
  });

  document.getElementById("full-file-close").addEventListener("click", async () => {
    state.fullFileOpen = false;
    await renderRhs();
    await renderLean();
  });

  // Hover-linking from checklist / detail rows back to paper highlights
  inspector.addEventListener("mouseover", (e) => {
    const target = e.target.closest("[data-hover-claims]");
    const raw = target ? target.dataset.hoverClaims : "";
    const ids = raw ? raw.split(",").filter(Boolean) : [];
    const same =
      ids.length === state.hoverClaimIds.size && ids.every((id) => state.hoverClaimIds.has(id));
    if (same) return;
    state.hoverClaimIds = new Set(ids);
    applyClaimClasses();
  });

  inspector.addEventListener("mouseleave", () => {
    if (!state.hoverClaimIds.size) return;
    state.hoverClaimIds.clear();
    applyClaimClasses();
  });

  inspector.addEventListener("input", (e) => {
    if (e.target && e.target.id === "detail-note-input") {
      const type = state.view === "bridge" ? "bridge" : "claim";
      const id = state.view === "bridge" ? state.selectedBridgeId : state.selectedClaimId;
      if (id) setItemNote(type, id, e.target.value);
    }
  });

  inspector.addEventListener("click", async (e) => {
    // Checklist controls
    if (e.target.closest("#copy-review-btn")) {
      await copyReviewNotes(e.target.closest("#copy-review-btn"));
      return;
    }

    if (e.target.closest("#reset-review-btn")) {
      resetReviewState();
      await renderChecklistView();
      return;
    }

    if (e.target.closest("#toggle-theorem-card")) {
      state.theoremOpen = !state.theoremOpen;
      await renderChecklistView();
      return;
    }

    if (e.target.closest("#toggle-scope")) {
      state.scopeOpen = !state.scopeOpen;
      await renderChecklistView();
      return;
    }

    if (e.target.closest("#toggle-direct")) {
      state.directOpen = !state.directOpen;
      await renderChecklistView();
      return;
    }

    const bridgeFilterBtn = e.target.closest("[data-bridge-filter]");
    if (bridgeFilterBtn) {
      state.bridgeClassFilter = bridgeFilterBtn.dataset.bridgeFilter;
      await renderChecklistView();
      return;
    }

    // Inline checkbox toggle in checklist
    const toggleStatusBtn = e.target.closest("[data-toggle-status]");
    if (toggleStatusBtn) {
      e.stopPropagation();
      const type = toggleStatusBtn.dataset.toggleStatus;
      const id = toggleStatusBtn.dataset.itemId;
      const cur = getItemReview(type, id).status;
      const next = cur === "checked" ? "unchecked" : "checked";
      setItemStatus(type, id, next);
      const scroll = rhsStack.scrollTop;
      await renderChecklistView();
      rhsStack.scrollTop = scroll;
      return;
    }

    // Detail bar navigation & review buttons
    if (e.target.closest("#back-to-checklist")) {
      await openChecklist({ push: true });
      return;
    }

    if (e.target.closest("#detail-mark-checked")) {
      const type = state.view === "bridge" ? "bridge" : "claim";
      const id = state.view === "bridge" ? state.selectedBridgeId : state.selectedClaimId;
      if (!id) return;
      const cur = getItemReview(type, id).status;
      setItemStatus(type, id, cur === "checked" ? "unchecked" : "checked");
      await renderRhs();
      return;
    }

    if (e.target.closest("#detail-mark-flagged")) {
      const type = state.view === "bridge" ? "bridge" : "claim";
      const id = state.view === "bridge" ? state.selectedBridgeId : state.selectedClaimId;
      if (!id) return;
      const cur = getItemReview(type, id).status;
      const next = cur === "flagged" ? "unchecked" : "flagged";
      setItemStatus(type, id, next);
      if (next === "flagged") state.noteOpen = true;
      await renderRhs();
      if (next === "flagged") {
        const ta = document.getElementById("detail-note-input");
        if (ta) ta.focus();
      }
      return;
    }

    if (e.target.closest("#detail-open-note")) {
      state.noteOpen = true;
      await renderRhs();
      const ta = document.getElementById("detail-note-input");
      if (ta) ta.focus();
      return;
    }

    if (e.target.closest("#detail-next-btn")) {
      const type = state.view === "bridge" ? "bridge" : "claim";
      const id = state.view === "bridge" ? state.selectedBridgeId : state.selectedClaimId;
      const target = nextPriorityTarget(type, id, "next-unreviewed");
      if (target) {
        if (target.type === "bridge") await selectBridge(target.id, { scrollPaper: true, push: true });
        else await selectClaim(target.id, { scrollPaper: true, push: true });
      }
      return;
    }

    // Open bridge or claim detail
    const openBridgeBtn = e.target.closest("[data-open-bridge]");
    if (openBridgeBtn) {
      await selectBridge(openBridgeBtn.dataset.openBridge, { scrollPaper: true, push: true });
      return;
    }

    const openClaimBtn = e.target.closest("[data-open-claim]");
    if (openClaimBtn && openClaimBtn.dataset.openClaim) {
      await selectClaim(openClaimBtn.dataset.openClaim, { scrollPaper: true, push: true });
      return;
    }

    // Contract requirement pill switcher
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

    // Open full file at specific declaration line
    const openBtn = e.target.closest("[data-open-file]");
    if (openBtn) {
      await openFullFile(openBtn.dataset.openFile, Number(openBtn.dataset.openLine));
      return;
    }

    if (e.target.closest("#toggle-full-file")) {
      state.fullFileOpen = !state.fullFileOpen;
      if (state.fullFileOpen) {
        const firstDef = definedByKeys()[0];
        const decl = firstDef ? declaration(firstDef) : declaration(theoremKeys()[0]);
        if (decl) state.activeFile = decl.file;
      }
      await renderRhs();
      await renderLean();
      return;
    }

    const snipLine = e.target.closest(".snippet-line");
    if (snipLine) {
      const linked = claimsForDecl(snipLine.dataset.decl);
      if (linked.length) {
        await selectClaim(linked[0].id, { scrollPaper: true, push: true });
      }
    }
  });

  leanCode.addEventListener("click", (e) => {
    const line = e.target.closest(".lean-line.is-hit");
    if (!line) return;
    const n = Number(line.dataset.line);
    const file = line.dataset.file;
    let matchedKey = null;
    for (const [key, decl] of Object.entries(state.regions.leanDeclarations || {})) {
      if (decl.file === file && n >= decl.startLine && n <= decl.endLine) {
        matchedKey = key;
        break;
      }
    }
    if (!matchedKey) return;
    const linked = claimsForDecl(matchedKey);
    if (linked.length) {
      selectClaim(linked[0].id, { scrollPaper: true, push: true });
    }
  });

  document.addEventListener("keydown", async (e) => {
    if (e.target && /^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)) return;
    if (e.key === "Escape" && state.view !== "checklist") {
      e.preventDefault();
      await openChecklist({ push: true });
      return;
    }
    if (state.view !== "checklist" && (e.key === "j" || e.key === "k")) {
      e.preventDefault();
      const type = state.view === "bridge" ? "bridge" : "claim";
      const id = state.view === "bridge" ? state.selectedBridgeId : state.selectedClaimId;
      const target = nextPriorityTarget(type, id, e.key === "j" ? "next" : "prev");
      if (target) {
        if (target.type === "bridge") await selectBridge(target.id, { scrollPaper: true, push: true });
        else await selectClaim(target.id, { scrollPaper: true, push: true });
      }
    }
  });

  window.addEventListener("popstate", async () => {
    const target = getUrlTarget();
    if (target && target.view === "bridge" && state.bridgeById.has(target.id)) {
      await selectBridge(target.id, { scrollPaper: true, skipUrl: true });
    } else if (target && target.view === "claim" && state.claimById.has(target.id)) {
      await selectClaim(target.id, { scrollPaper: true, skipUrl: true });
    } else {
      await openChecklist({ skipUrl: true });
    }
  });

  bindPaperEvents(paperHtmlRoot);

  async function boot() {
    try {
      const manifestUrl = siteUrl(MANIFEST_PATH);
      const resp = await fetch(manifestUrl);
      if (!resp.ok) throw new Error(`Failed to load ${MANIFEST_PATH}`);
      state.manifest = await resp.json();
      await loadProof();
    } catch (err) {
      showLoadError(err);
    }
  }

  if (document.readyState === "complete") boot();
  else window.addEventListener("load", boot);
})();
