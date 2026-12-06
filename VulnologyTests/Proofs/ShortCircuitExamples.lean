import VulnologyExamples.ShortCircuitExamples

namespace VulnologyTests.Proofs.ShortCircuitExamples

theorem case_768_nonleading_occurrence : (
open CWE CWE.ShortCircuit CWE.ShortCircuit.Examples in IncorrectShortCircuitEvaluation (third true) ∧ ¬ IncorrectShortCircuitEvaluation (third false)
) :=
CWE.ShortCircuit.Examples.third_operand

theorem case_768_effect_and_masking : (
open CWE CWE.ShortCircuit CWE.ShortCircuit.Examples in either.meaning ∧ either.masked true ∧ ¬ either.masked false
) :=
CWE.ShortCircuit.Examples.reachable

theorem case_768_unreachable_or_leading_only : (
open CWE CWE.ShortCircuit CWE.ShortCircuit.Examples in ¬ (Observation.mk .disjunction [bypassed]).meaning ∧ ¬ (Observation.mk .disjunction [{visited with leftChanged := true, rightChanged := false}]).meaning
) :=
CWE.ShortCircuit.Examples.unreachable

theorem case_768_missed_needs_evidence : (
open CWE CWE.ShortCircuit CWE.ShortCircuit.Examples in either.missed true [(true,false)] visited true false ∧ ¬ either.missed true [(false,false)] visited true false ∧ ¬ either.missed true [(true,false)] visited false false ∧ ¬ either.missed true [(true,false)] visited true true
) :=
CWE.ShortCircuit.Examples.missed_only_with_evidence

theorem case_768_permitted_bypass : (
open CWE CWE.ShortCircuit CWE.ShortCircuit.Examples in either.meaning ∧ bypassed ∈ either.trials ∧ ¬ IncorrectControlFlowScoping (bypassed.resume [.showBranch]).model ()
) :=
CWE.ShortCircuit.Examples.permitted_short_circuit

end VulnologyTests.Proofs.ShortCircuitExamples
