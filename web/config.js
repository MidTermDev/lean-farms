// Where the page reads from: the backend (server/, on Railway once deployed). Everything else (program ids, the
// official config, the checker key, the environments) comes from its /api/config.
window.LPM = {
  site: "https://proofs.leanclient.app",
  api: "https://lpm-api-production.up.railway.app", // the devnet deployment (Railway); empty: the same origin
  cluster: "devnet",
  // the published record log begins here (unix time): the watchdog checks the Awards from then on. The devnet
  // config's Awards before it were made by test runs against a local backend.
  watchFrom: 1796872600,
  // The market the page moves funds through, by cluster: pinned here, in the site's own file, not taken from the
  // backend (which could name another program). null: not deployed there, and the pages send nothing.
  markets: {
    devnet: { program: "88nS37ZUkjn15uGo7RoxTW3rPj56nJ11nBApmNMAfEPo", config: "Bx9fFP1ZTUjhjDeT5W9xvfjV8mGvehAn8mbDGtQRjKy" },
    "mainnet-beta": null,
  },
  // Nodes the page asks directly (not through the backend's relay) to read a bounty before it funds it or calls it
  // canonical: tried in order; if none answers, nothing is sent.
  verify: {
    devnet: ["https://api.devnet.solana.com"],
    "mainnet-beta": ["https://api.mainnet-beta.solana.com"],
  },
};
