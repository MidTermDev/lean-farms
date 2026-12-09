# make          the program: build/lean_farms.so (Lean 4.36, lean-toolchain; lean-solana-kit v0.2.0)
# make test     run it in LiteSVM (tests/, Rust) with the real SPL Token and Token-2022 programs: every instruction,
#               every refusal, and a long random run checked against a model after each step (STEPS=, SEED=)
# make proofs   check the standard (standard/FarmSafety) and the farm's theorems (LeanFarms/), and print what each
#               rests on
# make prove    the bytecode step: the kit's spec-gen, proof-gen and refine_auto on the build (Proof/); prints
#               PROVEN or NOT PROVEN (PROVE_TIMEOUT seconds, PROVE_MEM_GB of memory at most)
#
# The box is shared: every Lean build runs through scripts/run.sh (nice, 4 threads, a hard memory cap).
LAKE ?= lake
RUN ?= scripts/run.sh
KIT ?= .lake/packages/lean-solana-kit

all: build/lean_farms.so

build/lean_farms.so: LeanFarms/Program.lean lakefile.toml lean-toolchain
	$(RUN) $(LAKE) build LeanFarms.Program
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanFarms.Program LeanFarms.entrypoint -o $@ > /dev/null
	sha256sum $@

test: all
	nice cargo run --release --manifest-path tests/Cargo.toml

proofs:
	$(RUN) $(LAKE) build FarmSafety LeanFarms
	$(RUN) $(LAKE) env lean scripts/Axioms.lean

PROVE_TIMEOUT ?= 3600
PROVE_MEM_GB ?= 40
prove: all
	PROVE_TIMEOUT=$(PROVE_TIMEOUT) PROVE_MEM_GB=$(PROVE_MEM_GB) KIT=$(KIT) scripts/prove.sh lean_farms LeanFarms.Program LeanFarms

.PHONY: all test proofs prove
