# Lean Farms

A directory of Solana programs ranked by what is proven about them, and the bounties that pay for the proofs.

**The directory** (the front page of https://farms.leanclient.app): anyone lists a program's address, on mainnet or
devnet. For each one the backend reads, and keeps reading, three facts: whether the code can still be changed (is
there an upgrade authority), whether the code on chain is the build its proofs were checked against, and which
properties a Lean proof, accepted by the checker, establishes. Rows are ranked by that evidence alone; the top tier,
*Pure*, is a frozen program whose seven standard properties are proven of its deployed bytecode (no program can
reach it yet: one of the seven, exit, is proven of sources only so far). The page says what
is proven and under which assumptions; it does not say a protocol is good to use, and price risk is outside every
statement. [DESIGN.md §9](DESIGN.md).

**The proof bounties** (first built as *Lean Proof Market*; on-chain strings and service names keep that name):
bounties for Lean proofs about Solana programs. A sponsor escrows SOL or $LEAN for a proof of a statement about its
program (about the deployed bytecode under lean-solana-kit's sBPF model, or about a Lean model of the program); an
automatic checker rebuilds every submitted proof in a sandbox, re-checks it with two kernels against exactly the
frozen statement, and awards the first one that passes. The design, as built, is in [DESIGN.md](DESIGN.md).

| Where | What |
|---|---|
| `Market/`, `Treasury/` | the two on-chain programs, written in Lean (`make`, `make test`, `make proofs`) |
| `checker/` | the build host, the signer, the sandbox, the corpus of honest and malicious submissions; the binding program that reads a proof's export as data (`inside/bind.mjs`) |
| `server/` | the backend: the directory (chain facts, tiers), indexer, public API, uploads, the checker's job queue, the RPC relay |
| `web/` | the app (static, bundled with esbuild): the directory, program pages, the reference farm's app, the bounties |
| `farm/` | the reference farm: a staking program with no owner, written in Lean, the Farm Safety Standard v1.1 and the proofs that the farm's source meets it ([farm/README.md](farm/README.md)) |
| `scripts/` | devnet setup, the end-to-end run, the cranks, the watchdog, the farm's devnet demo, its faucet and its statement packages; the prover's tool for proofs uploaded as exports (`lf-prove.mjs`) |
| `deploy/` | the devnet deployment's settings and systemd units |

## Devnet deployment

**Devnet beta: the bounties run on devnet with test tokens, and checking is by invitation for now. Mainnet programs
are only read (their accounts, through a public node); nothing here transacts on mainnet.**

| | |
|---|---|
| App | https://farms.leanclient.app (the same app at https://proofs.leanclient.app and https://lean-proof-market.vercel.app) |
| API | https://lpm-api-production.up.railway.app (`/api/programs`, `/api/config`, `/api/bounties`, `/api/verdicts`, `/health`) |
| Cluster | Solana devnet; programs, configs, the test $LEAN mint and the pool are in [devnet.json](devnet.json) |
| Checker key | `EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w` |
| Reference farm | program `39VjbTbcV2BHxkvPRyJJDcTSADiZ2ehhgVqy8Ruc9vKM` (a candidate; no upgrade authority; takes SPL Token and, with metadata and group extensions only, Token-2022), demo farm `JBCmQsRSeNFewSNagzpv87c3wivAwdqCtGmBHNy5yUMJ`, app at https://farms.leanclient.app/#farm; the earlier programs `8nsfjAc2…` and `GYHtKD4f…` are superseded and still usable to claim and exit |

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

## Proving a standard slot without anyone running your code

*Built on branch `export-proofs`, not deployed yet: [DESIGN.md §3.12](DESIGN.md).* For a slot of the Farm Safety
Standard stated of a program's **bytes on chain**, you build the proof on your own machine and upload its *export*
(the kernel terms, as a file). The checker reads the file as data, with a binding program and two kernels; it
builds nothing of yours, so this path needs no invitation. Statements about a Lean source, and every custom
statement, still go through the source path above and its allow-list.

You need Node 18+, the official Lean 4.36.0 release (it ships `leanexport`, `leanchecker` and `nanoda_bin`) and a
Lake project that requires lean-solana-kit at the pinned version (`rev = "v0.2.0"`), with a library named `Bounty`.

```
# 1. the pinned standard and the decoding of the program's code, into your project (Bounty/…, Bounty/Built.lean)
node scripts/lf-prove.mjs init MyProject --standard farm-safety-v1.4 --program <address> --cluster devnet

# 2. write your adapter and your proof. The theorem must be named Solution.target, with no universe parameters:
#      def Bounty.Target : Prop := FarmSafety.P3 (FarmSafety.ofBuild Spec.Built.prog) My.adapter
#      theorem Solution.target : Bounty.Target := …
#    (or state the slot directly as the theorem's type). The proof may import and use anything of yours.

# 3. build, export, compress; the manifest beside the upload names its sha256, the slot and the adapter's hash
node scripts/lf-prove.mjs export MyProject My.Module --standard farm-safety-v1.4 --out upload.ndjson.gz

# 4. run exactly what the checker will run (the binding program, Lean's kernel, nanoda; its limits)
node scripts/lf-prove.mjs verify upload.ndjson.gz --project MyProject --standard farm-safety-v1.4
#    add --docker to run it inside the checker's own sandbox (needs Docker and the environment image). The checker's
#    second kernel is nanoda 0.4.33; the Lean release ships 0.4.17, and verify says which one it ran (NANODA=<path>
#    names a newer build of github.com/ammkrn/nanoda_lib)

# 5. commit and upload, as for any bounty: the commitment is over the upload's bytes
node scripts/lf-prove.mjs commitment upload.ndjson.gz <bounty> <payee>     # what Submit carries
curl -X POST -H 'Content-Type: application/gzip' --data-binary @upload.ndjson.gz \
  https://lpm-api-production.up.railway.app/api/submissions/<bounty>/<index>/archive
```

What to know before you upload:

* An upload is at most 48 MB compressed and 256 MB unpacked (the farm's proofs are 84 to 101 MB unpacked, 14 MB
  compressed), and must check within 900 CPU seconds and 6 GB per kernel. Out of time or memory is a refusal, not
  a retry: `verify` applies the same limits.
* A refused export makes your wallet wait before its next one is taken (ten minutes, doubling). Run `verify` first.
* The first time, the tool makes the standard's *trusted table* from your own environment (about two minutes) and
  stops unless its hash is the one pinned in `checker/standards.json`. If it stops, your project is not built with
  the pinned Lean and kit, or its copy of the standard was changed.
* The program must be one the model describes: sBPF version 3, loaded by the chain's strict loader exactly as the
  checker decodes it, calling only system calls the kit's model knows. `init` and `statement` refuse any other.
* Everything the *statement* depends on must be the pinned definitions: the slot, `ofBuild`, the decoding of the
  bytes, Lean's core and the kit under their own names. Only your adapter (any closed term of the adapter's type)
  and your proof are yours. The adapter may not read an `opaque` constant or a `partial` function; the only axioms
  anywhere in the file are `propext`, `Classical.choice` and `Quot.sound`.
* The record shows your adapter's hash and a rendering of it from the kernel's terms. A sponsor may have fixed the
  adapter by hash: `node scripts/lf-prove.mjs adapter MyProject My.Module My.adapter --standard …` prints yours.
* To sponsor such a bounty: `node scripts/lf-prove.mjs statement --standard farm-safety-v1.4 --slot P3 --program
  <address> --cluster devnet [--adapter <hash>] --api <backend>` makes the statement (eleven fields, no package)
  and prints the four values a `Post` carries; the app's "New bounty" form does the same.

No slot of the standard is proven of a build yet (the reference farm's seven are proven of its Lean source), so
today this path is exercised by the tests, with a stand-in standard whose slot is provable of a small build.

## Tests

```
make test                      # the programs in LiteSVM (Rust)
node tests/market-js.mjs web/src/market-fixtures.json
node web/test/farm.mjs         # the farm page's arithmetic and instructions against a LiteSVM run of the build (make farm-fixtures)
node server/test/run.mjs       # the backend on a fixture chain: the allow-list, the directory (facts, tiers, stale proofs)
node server/test/farms.mjs     # the reference farm on two clusters: the relay's rule, mainnet through the relay, lists and positions
node checker/test/api.mjs      # the checker's two processes against a mock backend: the allow-list, standard statements and their level, the data-only path
node checker/test/bind.mjs     # the binding program on real and crafted exports: every attack of DESIGN.md §3.12 refused (no Docker, no Lean)
node checker/test/elf.mjs      # the strict decoder of a program's bytes against Agave's own loader (solana-sbpf), on real and mutated files
node checker/test/data.mjs     # the data-only path through the sandbox, both kernels and the signer (--farm DIR: the farm's seven exports)
node checker/test/attacks.mjs   # attack files through the binding program and both kernels in the sandbox: which layer refuses each (--real: the checker's own limits)
node web/test/data.mjs         # the app's forms for a standard slot and an export upload, in a headless browser
node server/test/data.mjs      # the backend's side of it: descriptors, export uploads, bounds, the directory
checker/test/isolation.sh      # what the sandbox blocks
node checker/test/corpus.mjs   # every honest and malicious case through the real pipeline
scripts/e2e.sh local           # everything together on a local validator
```
