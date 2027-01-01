/* ==========================================================================
   autoground math — Certificate index
   Lists proofs from proofs/manifest.json and links to /<id>/.
   ========================================================================== */

(function () {
  "use strict";

  const listEl = document.getElementById("certificate-list");
  const errorEl = document.getElementById("index-error");

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function explorerHref(id) {
    return `${encodeURIComponent(id)}/`;
  }

  function countsFromSummary(summary) {
    if (!summary) return null;
    const total = Number(summary.totalRequirements) || 0;
    const grounded = Number(summary.truthCertified) || 0;
    const direct = summary.leanCertified;
    const divergences = summary.leanDivergence;
    const background = Number(summary.leanBackground) || 0;
    const scope = Number(summary.leanScope) || 0;
    const bridges = background + scope;
    if (!total && direct == null && divergences == null) return null;
    return {
      groundedLabel: total ? `${grounded}/${total} grounded` : "",
      direct: direct == null ? null : Number(direct),
      divergences: divergences == null ? null : Number(divergences),
      bridges: summary.leanBackground == null && summary.leanScope == null ? null : bridges,
    };
  }

  function renderCounts(counts) {
    if (!counts) return "";
    const bits = [];
    if (counts.groundedLabel) bits.push(`<span class="catalog-grounded">${escapeHtml(counts.groundedLabel)}</span>`);
    if (counts.direct != null) bits.push(`<span>${counts.direct} correspondences</span>`);
    if (counts.divergences != null) bits.push(`<span>${counts.divergences} divergences</span>`);
    if (counts.bridges != null) bits.push(`<span>${counts.bridges} bridges</span>`);
    return bits.length ? `<p class="catalog-counts">${bits.join("")}</p>` : "";
  }

  function renderCard(entry, counts) {
    const title = entry.title || entry.shortTitle || entry.id;
    const subtitle = entry.subtitle || "";
    const informal = entry.informalGroundTruth || "";
    const formal = entry.formalization || "";
    return `
      <article class="catalog-card">
        <div class="catalog-card-main">
          <h3><a href="${escapeHtml(explorerHref(entry.id))}">${escapeHtml(title)}</a></h3>
          ${subtitle ? `<p class="catalog-subtitle">${escapeHtml(subtitle)}</p>` : ""}
          <dl class="catalog-meta">
            ${
              informal
                ? `<div><dt>Informal ground truth</dt><dd>${escapeHtml(informal)}</dd></div>`
                : ""
            }
            ${
              formal
                ? `<div><dt>Formalization</dt><dd>${escapeHtml(formal)}</dd></div>`
                : ""
            }
          </dl>
          ${renderCounts(counts)}
        </div>
        <a class="catalog-open" href="${escapeHtml(explorerHref(entry.id))}">Open explorer</a>
      </article>
    `;
  }

  async function loadCounts(entry) {
    if (!entry.dataPath) return null;
    try {
      const resp = await fetch(entry.dataPath);
      if (!resp.ok) return null;
      const data = await resp.json();
      return countsFromSummary(data.summary || {});
    } catch (_err) {
      return null;
    }
  }

  async function boot() {
    try {
      const resp = await fetch("proofs/manifest.json");
      if (!resp.ok) throw new Error(`Failed to load proofs/manifest.json`);
      const manifest = await resp.json();
      const proofs = manifest.proofs || [];
      if (!proofs.length) {
        listEl.innerHTML = `<p class="catalog-status">No certificates are registered yet.</p>`;
        return;
      }
      const cards = await Promise.all(
        proofs.map(async (entry) => renderCard(entry, await loadCounts(entry)))
      );
      listEl.innerHTML = cards.join("");
    } catch (err) {
      listEl.innerHTML = "";
      errorEl.hidden = false;
      errorEl.textContent =
        (err && err.message ? err.message : String(err)) +
        " Serve the repository root over HTTP, e.g. python3 -m http.server 8000.";
    }
  }

  if (document.readyState === "complete") boot();
  else window.addEventListener("load", boot);
})();
