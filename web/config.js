// Where the page reads from: the backend (server/, on Railway once deployed), an index. What a wallet signs is built
// from the anchors pinned below (the market, the farm programs) and the nodes the page asks directly, not from it.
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
  // The reference farm's programs, by cluster: the one in force and the superseded ones whose positions still claim
  // and exit; `token2022`: the program takes Token-2022 mints. Pinned here like the market: the farm page builds
  // Open, Stake, Claim and Exit for these programs only, from accounts it reads from the `verify` nodes below.
  farms: {
    "mainnet-beta": { program: "3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x", superseded: [], token2022: true },
    devnet: { program: "39VjbTbcV2BHxkvPRyJJDcTSADiZ2ehhgVqy8Ruc9vKM", superseded: ["8nsfjAc2C9Ar7joqwqrSMvoXPMsr1McuxucbNfXHq8w2", "GYHtKD4fzYYdVFyHjSFApeF9zFa9zuiJsAdHoJNoZXWb"], token2022: true },
  },
  // The fair-presale launch programs (lean-launch), by cluster and venue: one build each for the Lean AMM copy,
  // Raydium CPMM and Meteora DAMM v2, { program, build (sha256 of the deployed .so) }; null: none. Pinned here like the
  // market: the pages build Announce, Contribute, Claim, Refund, Reclaim, TeamClaim and Finalize for these programs only.
  // `build`, `size`: the SHA-256 and length of the build's .so (lean-launch build/SHA256SUMS): F2, read by the pages; on
  // mainnet they build nothing for a program that is not frozen and of exactly these bytes (followed by zeros).
  // mainnet: the deployment of 2026-12-11 (lean-launch 1937adc, DEPLOY.md §4.8: --final, each dump equal to its build)
  // and its frozen lookup table. devnet: the v4 deployment (lean-launch e2bc2c4, devnet.json), the same program source.
  launches: {
    "mainnet-beta": { amm: { program: "3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG", build: "7ac182947e8949f1ea2f8f216127480bd618b69a1bc6ac9b2c81abdb2cdcb449", size: 58152 },
      cpmm: { program: "AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt", build: "de5d2581a7b1816e5d5343da1327ebc21e0034670775fc2af6e1a46c6284af75", size: 60160 },
      damm: { program: "3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx", build: "bc7c0a4f7aadc035fa6aae0e5ebbc8bd7ca1be933b02b151ee2b9914478df344", size: 58680 },
      alt: "AJEm4911Hhezf2i7rL9jGZp4gGdG8nP2QdyWmhbfVXzX" },
    devnet: { amm: { program: "9ZdUWupirbetjYc5FSsuLFE7xBsSc9LEwM1C3uFZGq8J", build: "ec6451da2aef7739b85e740a2b9fc3d2ca0863f66df8067c1afd0578557e352c", size: 64584 },
      cpmm: { program: "6dBM48nuy4M5EbxDro9uXFePVKeywN2McmkV8K2z6abP", build: "c669b135eadc47e1beb1dbcda5dd4f8eef0ea173971512765f91c6e8d8c3b0da", size: 66592 },
      damm: { program: "EFen8qeoojRCVpd8VVVK4cGkmTFEVt9TJJV8SG3TDAdg", build: "017b491b01199cebc39f7f1e0c073d0162161513875acee2ca43201ee79cf20c", size: 65144 },
      alt: "9T4ks5mBhimsvxxCbdUH2eNWRszN9zQW3o5qErxHHDmU" },
  },

  // Nodes the page asks directly (not through the backend's relay) before it builds a transaction or calls a vault
  // canonical. All are asked; at least `verifyMin` must answer and all that answer must give the same bytes. On
  // mainnet two is the least, whatever is written here. These are public endpoints that answer a browser today
  // (2026-12-10; OnFinality was dropped for answering 429 to every request; leorpc on 2026-12-11 for refusing browsers). Mainnet's second node is the owner's own (Helius): `__MAINNET_RPC__` is replaced in the deploy export only (scripts/deploy-site.sh), never committed.
  verify: {
    devnet: ["https://api.devnet.solana.com", "https://devnet.rpcpool.com"],
    "mainnet-beta": ["__MAINNET_RPC__", "https://solana-rpc.publicnode.com"],
  },
  verifyMin: { devnet: 1, "mainnet-beta": 2 },
};
