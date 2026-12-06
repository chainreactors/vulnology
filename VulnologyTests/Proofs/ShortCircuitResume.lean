import Vulnology.CWE.ShortCircuitResume

namespace VulnologyTests.Proofs.ShortCircuitResume

theorem case_768_to_705 : (
open CWE CWE.ShortCircuit in ∀ {b : Observation} {t : Trial} {allowed : List Location}, IncorrectShortCircuitEvaluation b.model → t ∈ b.trials → t.nextSite ≠ .right → (∀ site, b.model.effectful site → t ∈ b.trials → ∀ next ∈ allowed, next = site) → IncorrectControlFlowScoping (t.resume allowed).model ()
) :=
@CWE.ShortCircuit.to_705

end VulnologyTests.Proofs.ShortCircuitResume
