import Vulnology.CWE.ExceptionTypeDomain

namespace VulnologyTests.Proofs.ExceptionTypeDomain

theorem case_396_397_nominal_domain : (
open CWE.ExceptionType in ∀ {T : Type} (sub : T → T → Prop) (s : Site T), (∀ t, sub t t) → (∀ {x y z}, sub x y → sub y z → sub x z) → (∀ {t x y}, sub t x → sub t y → sub x y ∨ sub y x) → (TooBroad sub s ↔ CrossesBoundary sub s)
) :=
by intro T; exact CWE.ExceptionType.tooBroad_iff_crosses_boundary

theorem case_396_397_multiple_parents : (
open CWE.ExceptionType in ∃ (T : Type) (sub : T → T → Prop) (s : Site T), (∀ t, sub t t) ∧ (∀ {x y z}, sub x y → sub y z → sub x z) ∧ CrossesBoundary sub s ∧ ¬ TooBroad sub s
) :=
CWE.ExceptionType.multiple_parents_boundary

end VulnologyTests.Proofs.ExceptionTypeDomain
