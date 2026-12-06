import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace VulnologyTests.Proofs.ErrorHandlingPolicyModel__CWE684SpecifiedFunctionality

theorem case_392_to_684_published_contract_requires_signaling_the_encountered_error : (
open CWE in ∀ {C R A Doc : Type} (m : ErrorReplyReporting C R A)
    (p : SpecifiedBehavior.PublishedModel C Unit R A Doc) c doc,
  p.published c doc → (m.inScope c → (p.behavior doc).inScope c) →
  (∀ r, m.executed c r → m.encounteredError r → (p.behavior doc).specified c () r) →
  (∀ r a, m.returned c r a → (p.behavior doc).performs c () r a) →
  (∀ r a, m.encounteredError r → (p.behavior doc).conforms c () r a → m.indicatesFailure a = some true) →
  MissingReportOfErrorCondition m c → IncorrectProvisionOfSpecifiedFunctionality p c
) :=
open CWE in by
  rintro m p c doc public scopedCall required observed signals ⟨covered, r, a, ran, error, returned, missing⟩
  refine expected_behavior_violation_establishes_684_when_published public
    ⟨scopedCall covered, (), r, a, required r ran error, observed r a returned, ?_⟩
  intro conforming
  exact Bool.noConfusion (Option.some.inj (missing.symm.trans (signals r a error conforming)))

end VulnologyTests.Proofs.ErrorHandlingPolicyModel__CWE684SpecifiedFunctionality
