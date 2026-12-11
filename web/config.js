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
  // devnet: the v5 deployment of 2026-12-11 (lean-launch v5: the pool and LP terms; --final, each dump equal to its
  // build) and its frozen lookup table. mainnet: none yet. The v4 mainnet programs of 2026-12-11 (3n692Frk…, AYfyDUMD…,
  // 3mYWY2kg…) take v4 launches only, which this site no longer builds; v5 is pinned here once deployed on mainnet.
  launches: {
    "mainnet-beta": {},
    devnet: { amm: { program: "ANH4HVv4Y24vsAWkoGhzZF3exysbwoLzFifRC2rLkcYr", build: "f59dbc94c8cc8794094e4640b4550ddce97e5c9234e3ee3a815693e680786b93", size: 67872 },
      cpmm: { program: "6oPwgKsPy19qjZUDnefax5a37NDX2PZDx2rc4auidEbi", build: "2a8199db9f27c7c0748ae1a6fe4a7f9b8b017d915bd63ddb16a625f2a8405f9c", size: 73296 },
      damm: { program: "8uuutf6ixQ3Qu94jBJYhSq7Je5QjndoHPLcGuAAfuMzj", build: "798fcaec59565cda08bff856499acb0bd16d9b058882a868b120bf1c9ebae294", size: 70592 },
      alt: "5au8bW9zybU2DE9W1t4BLMKcdypJirRWbcUrh6o2exkR" },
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
