// Where the page reads from: the backend (server/, on Railway once deployed). Everything else (program ids, the
// official config, the checker key, the environments) comes from its /api/config.
window.LPM = {
  site: "https://proofs.leanclient.app",
  api: "https://lpm-api-production.up.railway.app", // the devnet deployment (Railway); empty: the same origin
  cluster: "devnet",
  // the published record log begins here (unix time): the watchdog checks the Awards from then on. The devnet
  // config's Awards before it were made by test runs against a local backend.
  watchFrom: 1796872600,
  // The market the page moves funds through, by cluster: its program, its config and the $LEAN mint, pinned here, in
  // the site's own file, not taken from the backend (which could name another program, config or mint). Every
  // transaction the page builds uses these and what it reads from the chain itself. null: not deployed there, and
  // the pages send nothing. (The earlier market programs are not pinned: the page builds nothing for their
  // bounties; the crank releases and refunds them.)
  markets: {
    devnet: { program: "88nS37ZUkjn15uGo7RoxTW3rPj56nJ11nBApmNMAfEPo", config: "Bx9fFP1ZTUjhjDeT5W9xvfjV8mGvehAn8mbDGtQRjKy", mint: "ErxbqYFSZU4iUvUvXMEmfhdvKB7RLeEwkfEZ2jz3UgzP" },
    "mainnet-beta": null,
  },
  // Nodes the page asks directly (not through the backend's relay) before it builds a transaction or calls a vault
  // canonical. All are asked; at least `verifyMin` must answer and all that answer must give the same bytes. On
  // mainnet two is the least, whatever is written here. These are public endpoints that answer a browser today
  // (2026-12-10); they limit requests: replace them with nodes of your own (two different providers).
  verify: {
    devnet: ["https://api.devnet.solana.com", "https://devnet.rpcpool.com"],
    "mainnet-beta": ["https://solana-rpc.publicnode.com", "https://solana.api.onfinality.io/public"],
  },
  verifyMin: { devnet: 1, "mainnet-beta": 2 },
};
