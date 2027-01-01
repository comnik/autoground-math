/* ==========================================================================
   autoground math — Paper-first explorer
   LHS: official paper with extracted claim overlays
   RHS: stacked theorem entry, Mathlib definitions, and certificate
   ========================================================================== */

(function () {
  "use strict";

  const MANIFEST_PATH = "proofs/manifest.json";

  const state = {
    manifest: null,
    proofEntry: null,
    data: null,
    regions: null,
    paperHtml: "",
    selectedClaimId: null,
    selectedReqId: null,
    hoverClaimId: null,
    activeFile: "",
    fullFileOpen: false,
    filter: "all",
    swapped: false,
    trustOpen: false,
    checkReports: {},
    leanCache: new Map(),
    reqById: new Map(),
    claimById: new Map(),
    reqByClaim: new Map(),
  };

  const pageTitle = document.getElementById("page-title");
  const paperHtmlRoot = document.getElementById("paper-html-root");
  const paperScroll = document.getElementById("paper-scroll");
  const inspector = document.getElementById("inspector");
  const fileTabs = document.getElementById("file-tabs");
  const leanCode = document.getElementById("lean-code");
  const leanScroll = document.getElementById("lean-scroll");
  const fullFile = document.getElementById("full-file");
  const trustPill = document.getElementById("trust-pill");
  const trustDrawer = document.getElementById("trust-drawer");
  const swapToggle = document.getElementById("swap-toggle");
  const leanNav = document.getElementById("lean-nav");
  const workbench = document.getElementById("workbench");
  const topbar = document.getElementById("topbar");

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
      case "out_of_scope":
        return "out of scope";
      default:
        return cat || "flagged";
    }
  }

  function updateUrl(claimId, push) {
    try {
      const url = new URL(window.location.href);
      if (state.swapped) url.searchParams.set("swap", "1");
      else url.searchParams.delete("swap");
      url.hash = claimId ? `#${encodeURIComponent(claimId)}` : "";
      if (push) history.pushState(null, "", url.toString());
      else history.replaceState(null, "", url.toString());
    } catch (_e) {}
  }

  function getUrlClaimId() {
    const raw = window.location.hash.replace(/^#/, "");
    return raw ? decodeURIComponent(raw) : "";
  }

  function getUrlSwapped() {
    try {
      return new URL(window.location.href).searchParams.get("swap") === "1";
    } catch (_e) {
      return false;
    }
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

  const CATEGORY_RANK = { certified: 0, scope: 1, background: 2, divergence: 3 };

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
    return String(text).replace(/<[^>]+>/g, "").slice(0, 72);
  }

  function defaultLeanFile() {
    if (state.regions && state.regions.defaultLeanFile) return state.regions.defaultLeanFile;
    const files = (state.regions && state.regions.leanFiles) || [];
    const statement = files.find((f) => f.role === "statement");
    return (statement && statement.path) || (files[0] && files[0].path) || "";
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

  function selectedClaim() {
    return state.selectedClaimId ? state.claimById.get(state.selectedClaimId) : null;
  }

  function theoremKeys() {
    const claim = selectedClaim();
    return (claim && claim.theorem && claim.theorem.decls) || [];
  }

  function definedByKeys() {
    const claim = selectedClaim();
    return (claim && claim.definedBy) || [];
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
    const related = relatedClaimIds();
    const selected = state.selectedClaimId;
    const hover = state.hoverClaimId;

    const paint = (el, claimId) => {
      el.classList.toggle("is-selected", claimId === selected);
      el.classList.toggle("is-related", related.has(claimId) && claimId !== selected);
      el.classList.toggle("is-hover", claimId === hover);
      el.classList.toggle("is-dimmed", !matchesFilter(claimId));
      el.classList.remove("tone-direct", "tone-divergence", "tone-bridge");
      el.classList.add(`tone-${claimTone(claimId)}`);
    };

    paperHtmlRoot.querySelectorAll(".claim[data-claim]").forEach((el) => paint(el, el.dataset.claim));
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
    return `
      <article class="lean-snippet" id="snippet-${escapeHtml(key)}" data-decl="${escapeHtml(key)}">
        <header class="snippet-head">
          <span class="snippet-label">${escapeHtml(decl.label)}</span>
          <button type="button" class="quiet-link" data-open-file="${escapeHtml(decl.file)}" data-open-line="${decl.startLine}">Open file</button>
        </header>
        <div class="snippet-body">${body.join("")}</div>
        ${decl.gloss ? `<p class="snippet-gloss">${escapeHtml(decl.gloss)}</p>` : ""}
      </article>
    `;
  }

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
    const formalizationPhrase = `
      <button type="button" class="heading-link" id="lean-link" title="${escapeHtml(entry.formalization || leanLabel)}">${escapeHtml(leanLabel)}</button>${
        upstream && entry.formalizationUrl
          ? ` from <a class="heading-link" id="upstream-link" href="${escapeHtml(entry.formalizationUrl)}" target="_blank" rel="noopener">${escapeHtml(upstream)}</a>`
          : ""
      }`;
    const statementPhrase = `<a class="heading-link" id="pdf-link" href="${escapeHtml(pdfHref)}" target="_blank" rel="noopener" title="${escapeHtml(entry.informalGroundTruth || informal)}">${escapeHtml(informal)}</a>`;

    topbar.classList.toggle("is-invalid", !verdict.valid);
    topbar.dataset.verdict = verdict.valid ? "valid" : "invalid";

    const claims = (state.regions && state.regions.claims) || [];
    const counts = { all: claims.length, direct: 0, divergence: 0, background: 0 };
    for (const claim of claims) {
      const cat = claimCategory(claim.id);
      if (cat === "certified") counts.direct += 1;
      else if (cat === "divergence") counts.divergence += 1;
      else counts.background += 1;
    }

    const filters = `
      <span class="heading-filters" id="triage" role="toolbar" aria-label="Claim triage">
        ${headingFilterChip("divergence", counts.divergence, "divergences", "divergence")}
        <span class="heading-sep" aria-hidden="true">|</span>
        ${headingFilterChip("background", counts.background, "bridges", "bridge")}
        <span class="heading-sep" aria-hidden="true">|</span>
        ${headingFilterChip("direct", counts.direct, "correspondences", "direct")}
      </span>`;

    if (verdict.valid) {
      pageTitle.innerHTML = `
        <span class="heading-verdict is-valid"><span class="heading-check" aria-hidden="true">✓</span> Verified</span>
        ${formalizationPhrase}
        against
        ${statementPhrase},
        <span class="heading-tail">highlighting ${filters}.</span>`;
    } else {
      pageTitle.innerHTML = `
        <span class="heading-verdict is-invalid">Could not verify</span>
        ${formalizationPhrase}
        against
        ${statementPhrase}:
        <span class="heading-failure">${escapeHtml(verdict.detail)}.</span>
        <span class="heading-tail">Highlighting ${filters}.</span>`;
    }

    const trust = (state.regions && state.regions.trustBoundary) || {};
    trustPill.setAttribute("aria-expanded", state.trustOpen ? "true" : "false");
    trustPill.classList.toggle("is-active", state.trustOpen);
    trustDrawer.hidden = !state.trustOpen;
    if (state.trustOpen) {
      trustDrawer.innerHTML = `
        <strong>Verified boundary.</strong> ${escapeHtml(trust.summary || "")}
        <p class="trust-grounded">${escapeHtml(verdict.grounded)}/${escapeHtml(verdict.total)} claims grounded.</p>
        <ul>${(trust.details || []).map((d) => `<li>${escapeHtml(d)}</li>`).join("")}</ul>
      `;
    }

    swapToggle.setAttribute("aria-pressed", state.swapped ? "true" : "false");
    swapToggle.classList.toggle("is-active", state.swapped);
  }

  function renderLeanNav() {
    leanNav.hidden = !state.swapped;
    if (!state.swapped) {
      leanNav.innerHTML = "";
      return;
    }
    const audit = (state.regions && state.regions.reverseAudit) || {};
    const coverage = audit.paperCoverage || {};
    const statementFile = defaultLeanFile();
    const decls = Object.entries((state.regions && state.regions.leanDeclarations) || {}).filter(
      ([, decl]) => decl.file === statementFile
    );
    leanNav.innerHTML = `
      <h3>Lean → paper</h3>
      <p class="rhs-note">${escapeHtml(audit.statement || "")}</p>
      <p class="rhs-note">Paper coverage: ${coverage.mappedClaims || 0}/${coverage.totalClaims || 0} extracted claims mapped. ${escapeHtml(coverage.note || "")}</p>
      <div class="lean-decl-list">
        ${decls
          .map(([key, decl]) => {
            const linked = claimsForDecl(key);
            const active = linked.some((claim) => claim.id === state.selectedClaimId) ? " is-active" : "";
            return `<button type="button" class="lean-decl${active}" data-decl="${escapeHtml(key)}">${escapeHtml(decl.label || key)}</button>`;
          })
          .join("")}
      </div>
      ${(audit.clauses || [])
        .map((clause) => {
          const links = (clause.claimIds || [])
            .map((cid) => `<button type="button" class="claim-link" data-claim="${escapeHtml(cid)}" title="${escapeHtml(cid)}">${escapeHtml(claimLabel(cid))}</button>`)
            .join("");
          const active = (clause.claimIds || []).includes(state.selectedClaimId) ? " is-active" : "";
          return `
            <div class="reverse-clause${active}">
              <div class="reverse-kind">${escapeHtml(clause.kind)}</div>
              <button type="button" class="reverse-lean" data-clause-claim="${escapeHtml((clause.claimIds || [])[0] || "")}">${escapeHtml(clause.lean)}</button>
              <p class="rhs-note">${escapeHtml(clause.note || "")}</p>
              <div class="lean-pills">${links}</div>
            </div>
          `;
        })
        .join("")}
    `;
  }

  async function renderInspector() {
    const claimId = state.selectedClaimId;
    if (!claimId) {
      inspector.innerHTML = `<p class="inspector-empty">Select a claim on the paper to see the theorem entry, Mathlib definitions, and certificate.</p>`;
      return;
    }

    const claim = selectedClaim();
    const truth = (state.data.truthNodes || {})[claimId];
    const reqId = state.selectedReqId || primaryReqForClaim(claimId);
    const req = reqId ? state.reqById.get(reqId) : null;
    const relatedReqs = (state.reqByClaim.get(claimId) || [])
      .map((id) => state.reqById.get(id))
      .filter(Boolean);
    const isCert = req && req.lean && req.lean.category === "certified";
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

    const catalog = (state.data && state.data.bridgeCatalog) || (state.regions && state.regions.bridgeCatalog) || {};
    const bridgeHtml = (claim.bridges || [])
      .map((id) => {
        const node = (state.data.leanNodes || {})[id];
        const meta = catalog[id] || {};
        const klass = meta.class ? ` bridge-card--${meta.class}` : "";
        return `
          <div class="bridge-card${klass}">
            <div class="bridge-id" title="${escapeHtml(id)}">${
              meta.label ? `<span class="bridge-class">${escapeHtml(meta.label)}</span>` : escapeHtml(id)
            }</div>
            <div class="bridge-text">${node ? node.html : escapeHtml(id)}</div>
          </div>
        `;
      })
      .join("");

    const statusHtml = req
      ? `<span class="inspector-status ${isCert ? "inspector-status--ok" : "inspector-status--flag"}">${
          isCert ? "✓ Lean certified" : `? ${escapeHtml(categoryLabel(req.lean.category))}`
        }</span>`
      : "";

    inspector.innerHTML = `
      <div class="inspector-kicker" title="${escapeHtml(claimId)}">
        ${req ? `<span class="inspector-num">${escapeHtml(req.number)}</span>` : ""}
        ${statusHtml}
      </div>
      <p class="inspector-claim">${truth ? truth.html : escapeHtml(claimLabel(claimId))}</p>

      <section class="rhs-block rhs-block--theorem">
        <div class="rhs-block-head">
          <h3>In theorem</h3>
          <span>BSD.lean</span>
        </div>
        <p class="rhs-note">${escapeHtml(theorem.note || "")}</p>
        ${theoremSnips.join("")}
      </section>

      <section class="rhs-block rhs-block--defined">
        <div class="rhs-block-head">
          <h3>Defined by</h3>
          <span>Mathlib</span>
        </div>
        ${definedSnips.join("")}
      </section>

      <section class="rhs-block rhs-block--bridge">
        <div class="rhs-block-head">
          <h3>Bridge / Certificate</h3>
          <span>correspondence.brief</span>
        </div>
        ${
          req
            ? `<p class="inspector-contract"><strong>Contract ${escapeHtml(req.number)}.</strong> ${escapeHtml(req.latex || req.text)}</p>`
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
        <p class="rhs-note">${escapeHtml(claim.bridgeNote || "")}</p>
        ${bridgeHtml}
        ${
          req && req.lean && req.lean.note
            ? `<div class="inspector-note">${req.lean.note}</div>`
            : ""
        }
        <button type="button" class="quiet-link" id="toggle-full-file">${
          state.fullFileOpen ? "Hide full file" : "Open full file"
        }</button>
      </section>
    `;
    typesetMath(inspector);
  }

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

    const path = state.activeFile;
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
        return `<div class="lean-line${hit ? " is-hit" : ""}${hit && state.selectedClaimId ? " is-selected" : ""}" data-line="${n}" data-file="${escapeHtml(path)}"><span class="lean-ln">${n}</span><span class="lean-src">${highlightLeanSource(line)}</span></div>`;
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

  function scrollChildInto(container, el) {
    const c = container.getBoundingClientRect();
    const e = el.getBoundingClientRect();
    const top = container.scrollTop + (e.top - c.top) - container.clientHeight / 2 + e.height / 2;
    container.scrollTop = Math.max(0, top);
  }

  function scrollPaperToClaim(claimId) {
    const htmlEl = paperHtmlRoot.querySelector(`#claim-${CSS.escape(claimId)}`);
    if (htmlEl) scrollChildInto(paperScroll, htmlEl);
  }

  async function selectClaim(claimId, opts = {}) {
    if (!state.claimById.has(claimId)) return;
    state.selectedClaimId = claimId;
    if (opts.reqId && (state.reqByClaim.get(claimId) || []).includes(opts.reqId)) {
      state.selectedReqId = opts.reqId;
    } else if (!opts.keepReq) {
      state.selectedReqId = primaryReqForClaim(claimId);
    }

    applyClaimClasses();
    renderHeader();
    renderLeanNav();
    await renderInspector();
    await renderLean();

    if (opts.scrollPaper) {
      requestAnimationFrame(() => scrollPaperToClaim(claimId));
    }
    if (!opts.skipUrl) updateUrl(claimId, Boolean(opts.push));
  }

  async function setSwapped(swapped, opts = {}) {
    state.swapped = Boolean(swapped);
    workbench.classList.add("is-swapping");
    workbench.classList.toggle("is-swapped", state.swapped);
    renderHeader();
    renderLeanNav();
    if (state.swapped) {
      state.fullFileOpen = true;
      if (!state.activeFile) state.activeFile = defaultLeanFile();
      await renderLean();
    }
    if (state.selectedClaimId) {
      requestAnimationFrame(() => scrollPaperToClaim(state.selectedClaimId));
    }
    window.setTimeout(() => workbench.classList.remove("is-swapping"), 180);
    if (!opts.skipUrl) updateUrl(state.selectedClaimId, Boolean(opts.push));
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

  async function openFullFile(file, line) {
    state.fullFileOpen = true;
    if (file) state.activeFile = file;
    await renderInspector();
    await renderLean();
    if (line) {
      const lineEl = leanCode.querySelector(`.lean-line[data-line="${line}"]`);
      if (lineEl) scrollChildInto(leanScroll, lineEl);
    }
    fullFile.scrollIntoView({ block: "nearest" });
  }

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

  function defaultClaimId() {
    const claims = (state.regions && state.regions.claims) || [];
    if (state.claimById.has("p1_ec_non_singular_proj")) return "p1_ec_non_singular_proj";
    return (claims[0] && claims[0].id) || "";
  }

  async function loadProof() {
    const entry = selectProofEntry();
    if (!entry) throw new Error("No proof is registered in the manifest");
    state.proofEntry = entry;
    const base = entry.basePath;
    const dataUrl = siteUrl(entry.dataPath);
    const regionsUrl = siteUrl(`${base}/paper_regions.json`);
    const paperUrl = siteUrl(`${base}/paper.html`);

    const [dataResp, regionsResp, paperResp] = await Promise.all([
      fetch(dataUrl),
      fetch(regionsUrl),
      fetch(paperUrl),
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
    state.swapped = getUrlSwapped();
    workbench.classList.toggle("is-swapped", state.swapped);
    renderLeanNav();
    await renderInspector();

    const requested = getUrlClaimId();
    const initial =
      requested && state.claimById.has(requested)
        ? requested
        : defaultClaimId();
    if (state.swapped) {
      state.fullFileOpen = true;
      await renderLean();
    }
    if (initial) {
      await selectClaim(initial, { scrollPaper: Boolean(requested), skipUrl: !requested });
    }
    updateUrl(requested && state.claimById.has(requested) ? requested : "", false);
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

  trustPill.addEventListener("click", () => {
    state.trustOpen = !state.trustOpen;
    renderHeader();
  });

  pageTitle.addEventListener("click", (e) => {
    const btn = e.target.closest("[data-filter]");
    if (!btn) return;
    state.filter = state.filter === btn.dataset.filter ? "all" : btn.dataset.filter;
    renderHeader();
    applyClaimClasses();
    const first = ((state.regions && state.regions.claims) || []).find((c) => matchesFilter(c.id));
    if (first && state.filter !== "all" && (!state.selectedClaimId || !matchesFilter(state.selectedClaimId))) {
      selectClaim(first.id, { scrollPaper: true, push: true });
    }
  });

  swapToggle.addEventListener("click", () => {
    setSwapped(!state.swapped, { push: true });
  });

  pageTitle.addEventListener("click", async (e) => {
    if (e.target.closest("#lean-link")) {
      await openFullFile(defaultLeanFile());
    }
  });

  leanNav.addEventListener("click", (e) => {
    const declBtn = e.target.closest("[data-decl]");
    if (declBtn) {
      const linked = claimsForDecl(declBtn.dataset.decl);
      if (linked.length) selectClaim(linked[0].id, { scrollPaper: true, push: true });
      return;
    }
    const clauseBtn = e.target.closest("[data-clause-claim]");
    if (clauseBtn && clauseBtn.dataset.clauseClaim) {
      selectClaim(clauseBtn.dataset.clauseClaim, { scrollPaper: true, push: true });
      return;
    }
    const claimBtn = e.target.closest("[data-claim]");
    if (claimBtn) selectClaim(claimBtn.dataset.claim, { scrollPaper: true, push: true });
  });

  fileTabs.addEventListener("click", async (e) => {
    const btn = e.target.closest(".file-tab");
    if (!btn) return;
    state.activeFile = btn.dataset.file;
    await renderLean();
  });

  document.getElementById("full-file-close").addEventListener("click", async () => {
    state.fullFileOpen = false;
    await renderInspector();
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

    const pill = e.target.closest("[data-scroll-snippet]");
    if (pill) {
      const snip = document.getElementById(`snippet-${pill.dataset.scrollSnippet}`);
      if (snip) snip.scrollIntoView({ block: "nearest" });
      return;
    }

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
      await renderInspector();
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
    const swapped = getUrlSwapped();
    if (swapped !== state.swapped) setSwapped(swapped, { skipUrl: true });
    const id = getUrlClaimId();
    if (id && state.claimById.has(id)) {
      selectClaim(id, { scrollPaper: true, skipUrl: true });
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
