# Lean Proof Market

Bounties for Lean proofs about Solana programs. A sponsor escrows SOL or $LEAN for a proof of a statement about its
program (about the deployed bytecode under lean-solana-kit's sBPF model, or about a Lean model of the program); an
automatic checker rebuilds every submitted proof in a sandbox, re-checks it with two kernels against exactly the
frozen statement, and awards the first one that passes. The design, as built, is in [DESIGN.md](DESIGN.md).

| Where | What |
|---|---|
| `Market/`, `Treasury/` | the two on-chain programs, written in Lean (`make`, `make test`, `make proofs`) |
| `checker/` | the build host, the signer, the sandbox, the corpus of honest and malicious submissions |
| `server/` | the backend: indexer, public API, uploads, the checker's job queue, the RPC relay |
| `web/` | the app (static, bundled with esbuild) |
| `scripts/` | devnet setup, the end-to-end run, the cranks, the watchdog |
| `deploy/` | the devnet deployment's settings and systemd units |

## Devnet deployment

**Devnet beta: test tokens only. Checking is by invitation for now.**

| | |
|---|---|
| App | https://proofs.leanclient.app (also https://lean-proof-market.vercel.app) |
| API | https://lpm-api-production.up.railway.app (`/api/config`, `/api/bounties`, `/api/verdicts`, `/health`) |
| Cluster | Solana devnet; programs, configs, the test $LEAN mint and the pool are in [devnet.json](devnet.json) |
| Checker key | `EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w` |

Anyone can browse, post a bounty and submit a proof. The checker, though, builds code only from wallets on an
allow-list (the owner's and invited testers'): its sandbox still runs on a shared machine, so until it has a server
of its own every other upload is stored and shown as *waiting for the checker (devnet beta: checking is by
invitation)*. A statement package is tied to a wallet by that wallet's signature over the package's hash (the app
asks the wallet to sign a message when you choose the package); a proof is tied to the wallet that signed its Submit
transaction. The rule is enforced by the backend's job queue and again by the build host and the signer themselves:
[DESIGN.md §3.11](DESIGN.md).

What runs where:

* **App**: Vercel project `lean-proof-market`, deployed from `web/` (`vercel deploy --cwd web --prod`); `web/config.js`
  names the API.
* **Backend**: Railway project `lean-proof-market`, service `lpm-api`, a volume at `/data`, built from the repository
  root with the `Dockerfile` (`railway up --service lpm-api --ci`; `.railwayignore` sends only `server/`, `web/src`
  and `checker/envs.json`). It holds no wallet key: its one secret is the bearer token the checker uses
  (`CHECKER_TOKEN`), and the key that signs upload receipts is made on its volume. It reads devnet's public RPC.
* **Checker, cranks, watchdog**: systemd services on the checker machine, `lpm-buildhost`, `lpm-signer`, `lpm-crank`
  and `lpm-watch`, in one slice (`lpm.slice`: 24 GB at most, sandbox containers included, low CPU weight, one
  sandbox at a time, no network inside it). `deploy/install.sh` installs them from a checkout of a commit;
  `deploy/devnet.env` has their settings. The role keys, the bearer token and the allow-list stay in
  `~/.config/lean-proof-market/devnet/` on that machine, outside the repository.

To invite a wallet, add its address to `~/.config/lean-proof-market/devnet/allow.txt` on the checker machine (one
per line). The checker reads the file again for every job and tells the backend; uploads of that wallet that were
waiting are then checked.

To check the checker yourself: `node scripts/watch.mjs --rpc <a devnet RPC URL> --api https://lpm-api-production.up.railway.app --market DV2gez4b5g35QkViJkAH4yju9rQJAAqWUC5rZ97oAhzJ --config GWdY798feiFuXCmGT4YUQffEoNjvZzrHtPEyRdtYw4qs --from 1796783000 --once`
(`--from`: the published record log begins on 2026-12-09; the config's few earlier Awards were made by test runs
against a local backend and are counted, not checked).

## Tests

```
make test                      # the programs in LiteSVM (Rust)
node tests/market-js.mjs web/src/market-fixtures.json
node server/test/run.mjs       # the backend on a fixture chain, the allow-list included
node checker/test/api.mjs      # the checker's two processes against a mock backend, the allow-list included
checker/test/isolation.sh      # what the sandbox blocks
node checker/test/corpus.mjs   # every honest and malicious case through the real pipeline
scripts/e2e.sh local           # everything together on a local validator
```
