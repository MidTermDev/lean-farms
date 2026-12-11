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
  // `build`, `size`: the SHA-256 and length of the build's .so (lean-launch build/ and build/SHA256SUMS, b8cfc87): F2, read by the pages; on
  // mainnet they build nothing for a program that is not frozen and of exactly these bytes (followed by zeros).
  // The ids are lean-launch's (launch.js PROGRAM_IDS, b82bb9e); none was on chain on 2026-12-11, and the pages read
  // that themselves: until a program is there they say "not deployed yet". `alt`: the cluster's frozen address lookup
  // table every Finalize is sent with (launch.js ALTS; null: none made yet, and a Finalize page offers to make one).
  launches: {
    "mainnet-beta": { amm: { program: "3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG", build: "aabed42af412a64f97df66c256e985ba00e2390174a7cd03a4e736429e10f0b2", size: 55928 }, cpmm: { program: "AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt", build: "aedca28bf389bfad8ca0345e6305cf2cd73e956269e2040ee47038f5d4805d31", size: 58096 }, damm: { program: "3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx", build: "093010c2875dd24010a86753508cd89912cf893c3922f56507feb1b10471d339", size: 56576 }, alt: null },
    devnet: { amm: { program: "5pMfKjV4JTk4PiAzFWwRqmcPpQN7izn3rvMFXT1tNJEw", build: "c638cb49634e31d986e0dcfc75f542ea06ce665f8588409c9cf220795c94335d", size: 62360 }, cpmm: { program: "3me9A7nv77QEQtc5YKvgWXYvYFtV1Hc3JCM4ZS6PvRKk", build: "defb76c889a70dd24ce8f86db08220dcdb92e1681f8e02f814e13776da63136f", size: 64528 }, damm: { program: "H789TidyLHEkgfiDaJXMXmwj73uTtGdrGK1K7khaQedB", build: "48b354d5592a5bc0a3058bad8002a76063858d6f9b6276874005607e5909b31b", size: 63040 }, alt: null },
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
