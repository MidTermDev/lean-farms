import Kit

/-! A stand-in for the Lean AMM in one test: it accepts every instruction and does nothing, so a buyback through it
receives no $LEAN and the treasury's own `min_out` check must refuse it. -/

namespace AmmStub

def entrypoint (_input : LeanSVM.Ptr) : LeanSVM.SolanaM Unit := pure ()

end AmmStub
