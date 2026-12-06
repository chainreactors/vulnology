import Vulnology.CWE.ErrorPageHandling

namespace VulnologyTests.Proofs.ErrorPageHandling

theorem case_756_to_755_response_contract_requires_a_custom_page : (
open CWE in ∀ {C R P A : Type} (m : ErrorPageBehavior C R P A)
  (unusual : C → R → Prop) (permitted : C → R → Option (P × A) → Prop) c,
  MissingCustomErrorPage m c →
  (∀ r, m.encounteredError c r → unusual c r) →
  (∀ r p a, m.encounteredError c r → m.returned c r p a → permitted c r (some (p,a)) → m.customized p = some true) →
  ImproperExceptionalConditionHandling (m.handling unusual permitted) c
) :=
open CWE in fun _ _ _ _ bad classify requiresCustom => ErrorPageBehavior.missingCustomPage_implies_exceptionalHandlingFailure bad classify requiresCustom

end VulnologyTests.Proofs.ErrorPageHandling
