import Vulnology.CWE.WebThreadSpecification

namespace VulnologyTests.Proofs.WebThreadSpecification

theorem case_383_prohibited_use : (
open CWE CWE.WebThreads in ∀ {S L T : Type} [DecidableEq S] [DecidableEq T] {call : Invocation S L T} {spec : CodeUseSpecification.Model S L T}, J2EEDirectUseOfThreads call → call.use ∈ spec.uses → spec.required call.use → spec.policy.decision call.use = .ok .prohibited → UseOfLowLevelFunctionality spec call.directAt
) :=
@CWE.WebThreads.prohibited_use

theorem case_383_permitted_use : (
open CWE CWE.WebThreads in ∀ {S L T : Type} [DecidableEq S] [DecidableEq T] {call : Invocation S L T} {spec : CodeUseSpecification.Model S L T}, spec.policy.decision call.use = .ok .permitted → ¬ UseOfLowLevelFunctionality spec call.directAt
) :=
@CWE.WebThreads.permitted_use

end VulnologyTests.Proofs.WebThreadSpecification
