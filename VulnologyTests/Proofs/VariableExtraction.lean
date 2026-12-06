import Vulnology.CWE.VariableExtraction

namespace VulnologyTests.Proofs.VariableExtraction

theorem case_621_unguarded : (
open CWE in ∀ {O N V : Type} {m : NameExtraction O N V} {o n v}, m.externalOperand o n → m.assigned o n v → ¬ m.guarded o → VariableExtractionError m o n v
) :=
@CWE.NameExtraction.unguarded

theorem case_621_unsound_domain : (
open CWE in ∀ {O N V : Type} {m : NameExtraction O N V} {o n v}, ∀ {candidate}, m.externalOperand o n → m.assigned o n v → m.admits o candidate → ¬ m.valid o candidate → VariableExtractionError m o n v
) :=
@CWE.NameExtraction.admits_invalid

theorem case_621_verified_domain : (
open CWE in ∀ {O N V : Type} {m : NameExtraction O N V} {o n v}, m.validated o n → ¬ VariableExtractionError m o n v
) :=
fun h bad => bad.2.2 h

theorem case_621_no_assignment : (
open CWE in ∀ {O N V : Type} {m : NameExtraction O N V} {o n v}, ¬ m.assigned o n v → ¬ VariableExtractionError m o n v
) :=
fun no bad => no bad.2.1

theorem case_621_internal_name : (
open CWE in ∀ {O N V : Type} {m : NameExtraction O N V} {o n v}, ¬ m.externalOperand o n → ¬ VariableExtractionError m o n v
) :=
fun no bad => no bad.1

end VulnologyTests.Proofs.VariableExtraction
