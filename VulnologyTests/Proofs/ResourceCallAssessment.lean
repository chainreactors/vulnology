import Vulnology.CWE.ResourceCallAssessment

namespace VulnologyTests.Proofs.ResourceCallAssessment

theorem case_1341_two_failed_attempts : (
CWE.ResourceTrace.Rule.meaning .repeated (⟨[.closeHandle 7 false false, .closeHandle 7 false false], ⟨1, by decide⟩, 7, ()⟩ : CWE.ResourceTrace.Evidence .repeated)
) :=
@of_decide_eq_true _ (CWE.ResourceTrace.instDecidableMeaning .repeated _) rfl

theorem case_1341_successful_open_between : (
¬ CWE.ResourceTrace.Rule.meaning .repeated (⟨[.closeHandle 7 true true, .openHandle 7, .closeHandle 7 false false], ⟨2, by decide⟩, 7, ()⟩ : CWE.ResourceTrace.Evidence .repeated)
) :=
@of_decide_eq_false _ (CWE.ResourceTrace.instDecidableMeaning .repeated _) rfl

theorem case_1341_unrelated_open_between : (
CWE.ResourceTrace.Rule.meaning .repeated (⟨[.closeHandle 7 true true, .openHandle 8, .closeHandle 7 false false], ⟨2, by decide⟩, 7, ()⟩ : CWE.ResourceTrace.Evidence .repeated)
) :=
@of_decide_eq_true _ (CWE.ResourceTrace.instDecidableMeaning .repeated _) rfl

end VulnologyTests.Proofs.ResourceCallAssessment
