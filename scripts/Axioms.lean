import Market.Proofs
import Treasury.Proofs

/-! `make proofs`: what each published theorem rests on (Lean's three standard axioms are `propext`,
`Classical.choice`, `Quot.sound`; anything else would be printed here). -/

#print axioms Market.Proofs.submit_ok
#print axioms Market.Proofs.award_ok
#print axioms Market.Proofs.veto_ok
#print axioms Market.Proofs.postCommon_ok
#print axioms Market.Proofs.postLean_pda
#print axioms Market.Proofs.initConfig_ok
#print axioms Market.Proofs.setConfig_ok
#print axioms Market.Proofs.keyWait_seq
#print axioms Market.Proofs.checkNamed_ok
#print axioms Market.Proofs.holdKeys_ok
#print axioms Market.Proofs.storeTerms_ok
#print axioms Market.Proofs.setDelayed_ok
#print axioms Market.Proofs.setDelayed_inForce
#print axioms Market.Proofs.checkPayee_ok
#print axioms Market.Proofs.contribute_ok
#print axioms Market.Proofs.settle_ok
#print axioms Market.Proofs.refundContributionSol_ok
#print axioms Market.Proofs.refundSol_ok
#print axioms Market.Proofs.releaseSol_ok
#print axioms Market.Proofs.fee_split
#print axioms Market.Proofs.releaseLean_checks
#print axioms Market.Proofs.payOutLean_checks
#print axioms Market.Proofs.refundLean_checks
#print axioms Market.Proofs.refundContributionLean_checks
#print axioms Market.Proofs.contributeLean_checks
#print axioms Market.Proofs.contributeSol_checks
#print axioms Market.Proofs.model_agave
#print axioms Market.Proofs.model_alloc
#print axioms Market.Proofs.model_succeeds
#print axioms Market.Proofs.release_layout_example
#print axioms Market.Proofs.refund_layout_example
#print axioms Market.Proofs.settle_layout_example
#print axioms Market.Proofs.contribute_layout_example
#print axioms Market.Proofs.setConfig_layout_example
#print axioms Market.Proofs.stack_example
#print axioms Market.Proofs.award_layout_example
#print axioms Treasury.Proofs.buyback_ok
#print axioms Treasury.Proofs.fund_checks
#print axioms Treasury.Proofs.sweep_checks
#print axioms Treasury.Proofs.set_ok
#print axioms Treasury.Proofs.init_pda
#print axioms Treasury.Proofs.buyback_layout_example
