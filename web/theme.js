// Runs before the page is drawn (a file of its own: the page's CSP runs no inline script).
// 1. The site moved from farms.leanclient.app to proofs.leanclient.app (2026-12-09). A browser keeps what a page
//    remembers per address, so the old address hands it over once, in the fragment of the link it sends the
//    visitor to (a fragment is not sent to any server): the theme, the wallet's name, the farm positions this
//    browser created and the notes of proofs committed but not yet uploaded. The old hash route goes along
//    (`#farm/X~h=…`); app.js turns it into the path it now is.
// 2. On arrival the new address takes that in: only values of the expected shape, and never over its own.
// 3. The theme chosen last.
(function () {
  var KEY = /^farm\.positions\.(mainnet-beta|devnet)\.[1-9A-HJ-NP-Za-km-z]{32,44}$/, B58 = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/, MARK = "~h=";
  try {
    if (location.hostname === "farms.leanclient.app") {
      var out = {}, keys = [], i, k, v, s = "";
      for (i = 0; i < localStorage.length; i++) { k = localStorage.key(i); if (KEY.test(k)) keys.push(k); }
      keys.sort(function (a, b) { return (b.indexOf(".mainnet-beta.") > 0) - (a.indexOf(".mainnet-beta.") > 0); }); // mainnet's first: real funds
      keys = keys.concat(["theme", "lpm.wallet", "lpm.pending"]);
      for (i = 0; i < keys.length; i++) {
        v = localStorage.getItem(keys[i]); if (!v) continue;
        out[keys[i]] = v; k = encodeURIComponent(JSON.stringify(out));
        if (k.length > 6000) { delete out[keys[i]]; continue; }
        s = k;
      }
      k = location.hash.split(MARK)[0];
      location.replace("https://proofs.leanclient.app/" + (s ? (k || "#") + MARK + s : k));
      return;
    }
    var at = location.hash.indexOf(MARK);
    if (at >= 0) {
      var got = {}; try { got = JSON.parse(decodeURIComponent(location.hash.slice(at + MARK.length))) || {}; } catch (e) {}
      history.replaceState(null, "", location.pathname + location.search + (at > 1 ? location.hash.slice(0, at) : ""));
      var list = function (x) { try { x = JSON.parse(x); return Array.isArray(x) ? x : []; } catch (e) { return []; } };
      Object.keys(got).slice(0, 40).forEach(function (key) {
        var val = got[key]; if (typeof val !== "string") return;
        if (key === "theme") { if ((val === "night" || val === "blue") && !localStorage.getItem("theme")) localStorage.setItem("theme", val); }
        else if (key === "lpm.wallet") { if (val.length <= 64 && !localStorage.getItem(key)) localStorage.setItem(key, val); }
        else if (key === "lpm.pending") {
          var mine = list(localStorage.getItem(key)), now = Date.now() / 1000;
          list(val).slice(0, 20).forEach(function (p) {
            if (p && B58.test(p.bounty) && Number.isInteger(p.index) && /^[0-9a-f]{64}$/.test(p.sha256) && Number.isInteger(p.t) && p.t > now - 86400 && p.t <= now + 600
              && !mine.some(function (m) { return m.bounty === p.bounty && m.index === p.index; })) mine.push({ bounty: p.bounty, index: p.index, sha256: p.sha256, t: p.t });
          });
          localStorage.setItem(key, JSON.stringify(mine));
        } else if (KEY.test(key)) { // this address's own come last, so that they are the ones kept
          var own = list(localStorage.getItem(key)), seen = {};
          localStorage.setItem(key, JSON.stringify(list(val).filter(function (a) { return typeof a === "string" && B58.test(a); }).slice(0, 50).concat(own)
            .filter(function (a) { return seen[a] ? false : (seen[a] = true); }).slice(-50)));
        }
      });
    }
  } catch (e) {}
  try { var t = localStorage.getItem("theme"); if (t) document.documentElement.dataset.theme = t; } catch (e) {}
})();
