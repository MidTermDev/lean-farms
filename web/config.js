// Where the page reads from: the backend (server/, on Railway once deployed). Everything else (program ids, the
// official config, the checker key, the environments) comes from its /api/config.
window.LPM = {
  api: "https://lpm-api-production.up.railway.app", // the devnet deployment (Railway); empty: the same origin
  cluster: "devnet",
};
