# Lean Proofs

A directory of Solana programs ranked by what is machine-checked about them. Farms (the app of a reference farm
that has no owner) and Bounties (which pay for the proofs) are pages of it: https://proofs.leanclient.app,
[/farms](https://proofs.leanclient.app/farms), [/bounties](https://proofs.leanclient.app/bounties).

**The directory** (the front page of https://proofs.leanclient.app): anyone lists a program's address, on mainnet or
devnet. For each one the backend reads, and keeps reading, three facts: whether the code can still be changed (is
there an upgrade authority), whether the code on chain is the build its proofs were checked against, and which
properties a Lean proof, accepted by the checker, establishes. Rows are ranked by that evidence alone; the top tier,
*Pure*, is a frozen program whose seven standard properties are proven of its deployed bytecode (no program can
reach it yet: one of the seven, exit, is proven of sources only so far). The page says what
is proven and under which assumptions; it does not say a protocol is good to use, and price risk is outside every
statement. [DESIGN.md §9](DESIGN.md).

**Bounties** (https://proofs.leanclient.app/bounties; first built as *Lean Proof Market*; on-chain strings and service names keep that name):
bounties for Lean proofs about Solana programs. A sponsor escrows SOL or $LEAN for a proof of a statement about its
program (about the deployed bytecode under lean-solana-kit's sBPF model, or about a Lean model of the program); an
automatic checker rebuilds every submitted proof in a sandbox, re-checks it with two kernels against exactly the
frozen statement, and awards the first one that passes. The design, as built, is in [DESIGN.md](DESIGN.md).

Every bounty is an **open vault**: any wallet can add to it (`Contribute`), and each contribution is recorded on
chain in a receipt of its own. If a proof is accepted the whole vault is paid to its author after the veto window
(SOL: 5% to the fee vault, which buys $LEAN; $LEAN: no fee). If none is, every contributor's refund is exact and
anyone can send it once the bounty has ended; nothing can be withdrawn before that, and the end is fixed when the
bounty is posted. A statement has one **canonical vault**, at an address derived from the statement itself, so that
funding for a standard slot of a program gathers in one place. Payout is decided by the checker's signed verdict:
the checker key is a trusted party, bounded by the veto window. [DESIGN.md §10](DESIGN.md).

| Where | What |
|---|---|
| `Market/`, `Treasury/` | the two on-chain programs, written in Lean (`make`, `make test`, `make proofs`) |
| `checker/` | the build host, the signer, the sandbox, the corpus of honest and malicious submissions |
| `server/` | the backend: the directory (chain facts, tiers), indexer, public API, uploads, the checker's job queue, the RPC relay |
| `web/` | the app (static, bundled with esbuild): the directory, program pages, the reference farm's app, the bounties |
| `farm/` | the reference farm: a staking program with no owner, written in Lean, the Farm Safety Standard v1.1 and the proofs that the farm's source meets it ([farm/README.md](farm/README.md)) |
| `scripts/` | devnet setup, the end-to-end run, the cranks, the watchdog, the farm's devnet demo, its faucet and its statement packages |
| `deploy/` | the devnet deployment's settings and systemd units |

## Devnet deployment

**Devnet beta: the bounties run on devnet with test tokens, and checking is by invitation for now. The directory
only reads mainnet programs. The reference farm's mainnet page moves real funds: the transactions are the
visitor's own, signed in their wallet; no service here holds a mainnet key.**

| | |
|---|---|
| App | https://proofs.leanclient.app (the same app at https://lean-proof-market.vercel.app; https://farms.leanclient.app, the address for a day, sends there, and links with the old hash routes still open their pages: [DESIGN.md §9.15](DESIGN.md)) |
| API | https://lpm-api-production.up.railway.app (`/api/programs`, `/api/config`, `/api/bounties`, `/api/verdicts`, `/health`) |
| Cluster | Solana devnet; programs, configs, the test $LEAN mint and the pool are in [devnet.json](devnet.json) |
| Checker key | `EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w` |
| Reference farm on mainnet | program `3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x` (frozen: no upgrade authority; the same build as devnet's). Real funds; under review; proven of the Lean source, the proof of the deployed bytes in progress: [DESIGN.md §9.14](DESIGN.md) |
| Reference farm | program `39VjbTbcV2BHxkvPRyJJDcTSADiZ2ehhgVqy8Ruc9vKM` (a candidate; no upgrade authority; takes SPL Token and, with metadata and group extensions only, Token-2022), demo farm `JBCmQsRSeNFewSNagzpv87c3wivAwdqCtGmBHNy5yUMJ`, app at https://proofs.leanclient.app/farms; the earlier programs `8nsfjAc2…` and `GYHtKD4f…` are superseded and still usable to claim and exit |

Anyone can list a program (the form on the front page, or
`curl -X POST -H 'Content-Type: application/json' -d '{"address":"…","cluster":"mainnet-beta"}' https://lpm-api-production.up.railway.app/api/programs`),
browse, post a bounty and submit a proof. The checker, though, builds code only from wallets on an
allow-list (the owner's and invited testers'): its sandbox still runs on a shared machine, so until it has a server
of its own every other upload is stored and shown as *waiting for the checker (devnet beta: checking is by
invitation)*. A statement package is tied to a wallet by that wallet's signature over the package's hash (the app
asks the wallet to sign a message when you choose the package); a proof is tied to the wallet that signed its Submit
transaction. The rule is enforced by the backend's job queue and again by the build host and the signer themselves:
[DESIGN.md §3.11](DESIGN.md).

**The reference farm is under review: devnet beta, test tokens only.** The standard's seven properties (P1 to P7) are
proven of its Lean source; the proof that the deployed bytes do what the source says is in progress, so its row in
the directory reads "Frozen, partly proven" with seven source-level slots, as the directory computes it for any
program. A visitor can get test stake tokens (1,000 per wallet per day), stake, claim, claim and exit, exit, and
open a farm of their own: [DESIGN.md §9.10](DESIGN.md).

What runs where:

* **App**: Vercel project `lean-proof-market`, deployed from `web/` (`vercel deploy --cwd web --prod`); `web/config.js`
  names the API.
* **Backend**: Railway project `lean-proof-market`, service `lpm-api`, a volume at `/data`, built from the repository
  root with the `Dockerfile` (`railway up --service lpm-api --ci`; `.railwayignore` sends only `server/`, `web/src`,
  `checker/envs.json` and `checker/standards.json`). It holds no wallet key: its one secret is the bearer token the checker uses
  (`CHECKER_TOKEN`), and the key that signs upload receipts is made on its volume. It reads devnet's public RPC, and for
  the directory's mainnet rows mainnet's public RPC (account reads only; `MAINNET_RPC_URL` names another node).
* **Checker, cranks, watchdog, faucet**: systemd services on the checker machine, `lpm-buildhost`, `lpm-signer`,
  `lpm-crank`, `lpm-watch` and `lpm-faucet` (mints the devnet test stake token; its key stays on that machine), in one slice (`lpm.slice`: 24 GB at most, sandbox containers included, low CPU weight, one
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
node web/test/routes.mjs       # the site's addresses: every old hash route and its path, what each host serves and redirects, the hand-over (after `npm run build` in web/)
node web/test/farm.mjs         # the farm page's arithmetic and instructions against a LiteSVM run of the build (make farm-fixtures)
node server/test/run.mjs       # the backend on a fixture chain: the allow-list, the directory (facts, tiers, stale proofs)
node server/test/farms.mjs     # the reference farm on two clusters: the relay's rule, mainnet through the relay, lists and positions
node checker/test/api.mjs      # the checker's two processes against a mock backend: the allow-list, standard statements and their level
checker/test/isolation.sh      # what the sandbox blocks
node checker/test/corpus.mjs   # every honest and malicious case through the real pipeline
scripts/e2e.sh local           # everything together on a local validator
```
