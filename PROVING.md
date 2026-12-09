# The compiled program: what was tried

The theorems in `LeanFarms/` are about the Lean source. Whether `build/lean_farms.so` does what the source says is
a separate statement, which lean-solana-kit can prove automatically for small programs:

    theorem lean_farms_refines : RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler)
      Built.lean_farms LeanFarms.entrypoint := by refine_auto …

`make prove` (scripts/prove.sh) writes the build as a Lean definition (`Proof/Built/lean_farms.lean`, the kit's
spec-gen), the theorem and the facts the tactic needs (`Proof/lean_farms.lean`, the kit's proof-gen), and asks Lean
to check them, niced, on 4 threads, in a systemd scope with a hard memory cap.

## Result: not proven

Tried once, on 2026-12-09, with a cap of 40 GB and a limit of 40 minutes:

* the build is 2,029 instructions (16,568 bytes); its decoded definition is a 346 kB Lean file;
* the generator found what it looks for (the account walk and its eight `nextCursor` calls, the multiply-and-divide
  callee and its division loop, one `sol_invoke_signed_c`, fifteen branches that meet again);
* Lean reached the cap after about 3 minutes while checking the decoded build itself (`Proof.Built.lean_farms`,
  41.7 GB resident when the kernel's memory controller stopped it), before `refine_auto` started.

This is what the kit's own notes predict (`Spec/AUTO.md`, "Large CPI programs": a build of 937 instructions needs
about 25 GB for its decoded module alone and about 15 minutes and 30 GB to step, and was not finished). The largest
program with calls the tactic has proven is 25 lines of source (5.5 minutes, 19 GB). The cap was not raised: the
machine is shared.

So for this build:

* **proven at source level**: P1 to P7 (`LeanFarms.p1` … `p7`);
* **proven at bytecode level**: nothing;
* **tested**: the build, in LiteSVM against the real SPL Token program (`make test`).

## What would close it

1. The refinement itself. Per the kit's notes it needs per-handler proofs (each `@[noinline]` function proven once
   instead of re-stepped at every exit) and a cheaper check of a decoded build. The program is already split into
   small `@[noinline]` handlers for that.
2. `∀ s c s', LeanFarms.entrypoint input s = .err c s' → c ≠ 0` (the source never fails with code 0), which
   `FarmSafety.Pn.of_build` (n = 1, 2, 3, 5, 6, 7) ask for besides the refinement. It is true by inspection (every
   failure is a `require` with a constant error or a failed call's own nonzero code) and not yet proven.
3. With 1 and 2, P1, P2, P3, P5, P6 and P7 hold of the build by `FarmSafety.Pn.of_build`. P4 does not follow:
   there is no `P4.of_build`. It asks that a run exists, and a refinement that speaks of runs that finish cannot
   give that.
