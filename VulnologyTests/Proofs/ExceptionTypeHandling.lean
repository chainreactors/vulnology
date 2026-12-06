import Vulnology.CWE.ExceptionTypeHandling

namespace VulnologyTests.Proofs.ExceptionTypeHandling

theorem case_396_response_contract : (
open CWE CWE.ExceptionType in ∀ {T L R : Type} {sub : T → T → Prop} (sites : L → Site T) (m : ExceptionalConditionHandling L T R) (l : L) (response : Option R), CatchForGenericException sub (sites l) → m.inScope l → m.reached l → m.unusual l (sites l).nominal → m.holds l (sites l).nominal → m.responded l (sites l).nominal response → (∀ t, m.intended l t response → ∃ b ∈ (sites l).bounds, sub t b) → ImproperExceptionalConditionHandling m l
) :=
by intro T L R sub; exact CWE.ExceptionType.catch_implies_755

theorem case_397_emitted_response_contract : (
open CWE CWE.ExceptionType in ∀ {T L C : Type} {sub : T → T → Prop} (sites : L → Site T) (m : ExceptionalConditionManagement L C T) (l : L) (cause : C), ThrowsForGenericException sub (sites l) → m.handling.inScope l → m.handling.reached l → m.handling.unusual l cause → m.handling.holds l cause → m.handling.responded l cause (some (sites l).nominal) → (∀ t, m.handling.intended l cause (some t) → ∃ b ∈ (sites l).bounds, sub t b) → ImproperExceptionalConditionManagement m l
) :=
by intro T L C sub; exact CWE.ExceptionType.signal_implies_703

theorem case_396_397_prepared_boundary : (
open CWE CWE.ExceptionType in ∃ m : ExceptionalConditionManagement Unit Nat Nat, CatchForGenericException Nat.le ⟨.handler, 1, [0]⟩ ∧ ThrowsForGenericException Nat.le ⟨.throwsClause, 1, [0]⟩ ∧ ¬ ImproperExceptionalConditionHandling m.handling () ∧ ¬ ImproperExceptionalConditionManagement m ()
) :=
CWE.ExceptionType.appropriate_responses_boundary

end VulnologyTests.Proofs.ExceptionTypeHandling
