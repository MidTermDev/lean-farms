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
  // devnet: the v3 deployment (lean-launch 1436381, devnet.json: --final, each dump equal to its build), and its frozen
  // lookup table. mainnet: no build exists yet (its fee addresses are pending), so nothing is pinned and the pages say
  // "not deployed yet" there and build nothing.
  launches: {
    "mainnet-beta": { amm: null, cpmm: null, damm: null, alt: null },
    devnet: { amm: { program: "2hBNXjjw1A2WoL18oXvrNCxm7LvEAqZ9BR6fSS9nLLKg", build: "b309b63b95a5e816f460644b3d7be0c9fb274be66243a582b91ba990488a7a85", size: 64320 },
      cpmm: { program: "BrshD1zxda84WwEufn99r9z4JqvEazM9ngfy4cJYTvWD", build: "5b005a5aca493305faf74505a99505fe8986de2428eae66c09bfd580ce5e1915", size: 66376 },
      damm: { program: "GufiF1SkXDVYNboDWGXY2pkThueobWAc27AacM3SZBGd", build: "1b066081bb0706c794fc52b39b640db600f5700d497416ce126f623ead2cdcd5", size: 64888 },
      alt: "9T4ks5mBhimsvxxCbdUH2eNWRszN9zQW3o5qErxHHDmU" },
  },
  // Nodes the page asks directly (not through the backend's relay) before it builds a transaction or calls a vault
  // canonical. All are asked; at least `verifyMin` must answer and all that answer must give the same bytes. On
  // mainnet two is the least, whatever is written here. These are public endpoints that answer a browser today
  // (2026-12-10; OnFinality was dropped for answering 429 to every request); they limit requests: replace them with nodes of your own (two different providers).
  verify: {
    devnet: ["https://api.devnet.solana.com", "https://devnet.rpcpool.com"],
    "mainnet-beta": ["https://solana-rpc.publicnode.com", "https://solana.leorpc.com/?api_key=FREE"],
  },
  verifyMin: { devnet: 1, "mainnet-beta": 2 },
};
