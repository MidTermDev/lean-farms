// Where the page reads from: the backend (server/, on Railway once deployed). Everything else (program ids, the
// official config, the checker key, the environments) comes from its /api/config.
window.LPM = {
  api: "", // e.g. "https://lean-proof-market-api.up.railway.app"; empty: the same origin
  cluster: "devnet",
};
