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
  // `build`, `size`: the SHA-256 and length of the build's .so (lean-launch build/, ea2eb6b): F2, read by the pages; on
  // mainnet they build nothing for a program that is not frozen and of exactly these bytes (followed by zeros).
  // The ids are lean-launch's (launch.js PROGRAM_IDS, ea2eb6b); none was on chain on 2026-12-11, and the pages read
  // that themselves: until a program is there they say "not deployed yet". `alt`: the cluster's frozen address lookup
  // table every Finalize is sent with (launch.js ALTS; null: none made yet, and a Finalize page offers to make one).
  launches: {
    "mainnet-beta": { amm: { program: "3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG", build: "de5956fd18ad036d334ff179be54d77df6eb92dd75a5a1a4afe4fde8d9f6738d", size: 52072 }, cpmm: { program: "AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt", build: "d3c0c6171e26630b1b34df233397180d2f5c99df8fea31c548fb4cd07681a5d0", size: 54112 }, damm: { program: "3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx", build: "5ffa3cbacfb132d377b7b92fa6e36964571c43ac16e1368b45892e56124e6128", size: 53184 }, alt: null },
    devnet: { amm: { program: "5pMfKjV4JTk4PiAzFWwRqmcPpQN7izn3rvMFXT1tNJEw", build: "b00145b52ec6fef6469e49e2ef75ee6e0467449ee5f15e23f3de8b23556e42ac", size: 52072 }, cpmm: { program: "3me9A7nv77QEQtc5YKvgWXYvYFtV1Hc3JCM4ZS6PvRKk", build: "70e72d3c8b3b4d289d393b3ec25de5ad12a3a5ee1ff874d25802a3d5a753839f", size: 54112 }, damm: { program: "H789TidyLHEkgfiDaJXMXmwj73uTtGdrGK1K7khaQedB", build: "32d4025ca35ce627e516cb1f92b05fd40fae74f55a97f835d3382db31a95e2f8", size: 53184 }, alt: null },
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
