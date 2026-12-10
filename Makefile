# make          both programs: build/market.so, build/treasury.so (Lean 4.36, lean-toolchain; lean-solana-kit v0.2.0)
# make test     run them in LiteSVM (tests/, Rust): every instruction and failure path of DESIGN.md §7.5, with the
#               real SPL Token, Token-2022 and the Lean AMM's mainnet build (tests/programs/lean_amm.so)
# make fixtures the same run, writing the instructions it sent and the accounts they left to
#               web/src/market-fixtures.json; then web/src/market.js is checked against them (tests/market-js.mjs)
# make proofs   the source theorems (Market/Proofs.lean, Treasury/Proofs.lean), checked, and what each rests on
# make prove    lsk prove's bytecode step for each build: spec-gen, proof-gen, refine_auto (Proof/); prints PROVEN
#               or NOT PROVEN for each (PROVE_TIMEOUT seconds, PROVE_MEM_GB of memory at most)
# make onchain PROGRAM=<address> SO=build/market.so [URL=devnet]   is that program this build?
#
# The box is shared: everything runs under nice with LEAN_NUM_THREADS=4.
LAKE ?= lake
NICE ?= nice
KIT ?= .lake/packages/lean-solana-kit
export LEAN_NUM_THREADS ?= 4

all: build/market.so build/market-devnet.so build/treasury.so

# the devnet build: the same source with the floor of `delay` at 30 s (Market.entrypointDevnet) instead of two days
build/market-devnet.so: Market/Program.lean lakefile.toml lean-toolchain
	$(NICE) $(LAKE) build Market.Program
	mkdir -p build
	$(NICE) $(LAKE) exe lean-svm build Market.Program Market.entrypointDevnet -o $@ > /dev/null
	sha256sum $@

build/market.so: Market/Program.lean lakefile.toml lean-toolchain
	$(NICE) $(LAKE) build Market.Program
	mkdir -p build
	$(NICE) $(LAKE) exe lean-svm build Market.Program Market.entrypoint -o $@ > /dev/null
	sha256sum $@

build/treasury.so: Treasury/Program.lean lakefile.toml lean-toolchain
	$(NICE) $(LAKE) build Treasury.Program
	mkdir -p build
	$(NICE) $(LAKE) exe lean-svm build Treasury.Program Treasury.entrypoint -o $@ > /dev/null
	sha256sum $@

build/amm_stub.so: tests/AmmStub.lean
	$(NICE) $(LAKE) build AmmStub
	$(NICE) $(LAKE) exe lean-svm build AmmStub AmmStub.entrypoint -o $@ > /dev/null

test: all build/amm_stub.so
	$(NICE) cargo run --release --manifest-path tests/Cargo.toml

fixtures: all build/amm_stub.so
	FIXTURES=$(CURDIR)/web/src/market-fixtures.json $(NICE) cargo run --release --manifest-path tests/Cargo.toml
	node tests/market-js.mjs web/src/market-fixtures.json

proofs:
	$(NICE) $(LAKE) build Market.Proofs Treasury.Proofs
	$(NICE) $(LAKE) env lean scripts/Axioms.lean

PROVE_TIMEOUT ?= 3600
PROVE_MEM_GB ?= 24
prove: all
	PROVE_TIMEOUT=$(PROVE_TIMEOUT) PROVE_MEM_GB=$(PROVE_MEM_GB) KIT=$(KIT) scripts/prove.sh market Market.Program Market
	PROVE_TIMEOUT=$(PROVE_TIMEOUT) PROVE_MEM_GB=$(PROVE_MEM_GB) KIT=$(KIT) scripts/prove.sh treasury Treasury.Program Treasury

onchain: all
	scripts/onchain.sh $(PROGRAM) $(SO) $(or $(URL),devnet)

# the farm page's fixtures: farm/build/lean_farms.so run in LiteSVM (tests/farm-fixtures), then web/src/farm.js against them
farm-fixtures:
	FIXTURES=$(CURDIR)/web/src/farm-fixtures.json $(NICE) cargo run --release --manifest-path tests/farm-fixtures/Cargo.toml
	node web/test/farm.mjs

.PHONY: all test fixtures farm-fixtures proofs prove onchain
