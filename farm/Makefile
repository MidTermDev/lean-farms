# make          the program: build/lean_farms.so (Lean 4.36, lean-toolchain; lean-solana-kit v0.2.0)
# make test     run it in LiteSVM (tests/, Rust) with the real SPL Token and Token-2022 programs: every instruction,
#               every refusal, and a long random run checked against a model after each step (STEPS=, SEED=)
# make proofs   check the standard (standard/FarmSafety) and the farm's theorems (LeanFarms/), and print what each
#               rests on
# make prove    the bytecode step (Proof/, PROVING.md): the build as Lean definitions, then what is proven of it,
#               checked by Lean's kernel, and what each theorem rests on (PROVE_MEM of memory at most; progress in
#               build/prove/progress.log)
# make built    write the build as Lean definitions again (Proof/Built/, scripts/built-gen.mjs)
# make check-built  the definitions are the file's: its sha256, the generator run again and compared, and the kit's
#               reader of a program file run on it (scripts/CheckBuilt.lean)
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

PROVE_MEM ?= 48G
prove: check-built
	mkdir -p build/prove
	rm -f build/prove/progress.log
	FARM_LOG=$(CURDIR)/build/prove/progress.log MEM=$(PROVE_MEM) $(RUN) $(LAKE) build Proof.Farm.Slots
	MEM=$(PROVE_MEM) $(RUN) $(LAKE) env lean scripts/BuildAxioms.lean

built: all
	node scripts/built-gen.mjs build/lean_farms.so lean_farms Proof/Built

check-built: all
	@test "$$(sha256sum build/lean_farms.so | cut -d' ' -f1)" = "$$(sed -n 's/^def lean_farms_sha256 : String := "\(.*\)"$$/\1/p' Proof/Built/lean_farms.lean)" \
	  || { echo "build/lean_farms.so is not the file Proof/Built was written from"; exit 1; }
	@rm -rf build/tmp/built && mkdir -p build/tmp/built
	@node scripts/built-gen.mjs build/lean_farms.so lean_farms build/tmp/built > /dev/null
	@sed -i 's/^import build\.tmp\.built\./import Proof.Built./' build/tmp/built/lean_farms_insns.lean
	@cmp build/tmp/built/lean_farms.lean Proof/Built/lean_farms.lean && cmp build/tmp/built/lean_farms_insns.lean Proof/Built/lean_farms_insns.lean
	$(RUN) $(LAKE) build Proof.Built.lean_farms
	$(RUN) $(LAKE) env lean --run scripts/CheckBuilt.lean build/lean_farms.so

.PHONY: all test proofs prove built check-built
