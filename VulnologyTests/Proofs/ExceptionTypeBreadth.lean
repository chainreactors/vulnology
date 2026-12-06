import Vulnology.CWE.ExceptionTypeBreadth

namespace VulnologyTests.Proofs.ExceptionTypeBreadth

theorem case_396_broad_handler : (
open CWE CWE.ExceptionType in CatchForGenericException Nat.le ⟨.handler, 2, [0, 1]⟩
) :=
by letI : DecidableRel Nat.le := Nat.decLe; decide

theorem case_396_approved_upper_bound : (
open CWE CWE.ExceptionType in ¬ CatchForGenericException Nat.le ⟨.handler, 2, [0, 2]⟩
) :=
by letI : DecidableRel Nat.le := Nat.decLe; decide

theorem case_397_declaration : (
open CWE CWE.ExceptionType in ThrowsForGenericException Nat.le ⟨.throwsClause, 2, [0, 1]⟩
) :=
by letI : DecidableRel Nat.le := Nat.decLe; decide

theorem case_397_operand : (
open CWE CWE.ExceptionType in ThrowsForGenericException Nat.le ⟨.raiseOperand, 2, [0, 1]⟩
) :=
by letI : DecidableRel Nat.le := Nat.decLe; decide

theorem case_397_specific_operand : (
open CWE CWE.ExceptionType in ¬ ThrowsForGenericException Nat.le ⟨.raiseOperand, 0, [1]⟩
) :=
by letI : DecidableRel Nat.le := Nat.decLe; decide

theorem case_396_397_distinct_sites : (
open CWE CWE.ExceptionType in ∀ {T : Type} {sub : T → T → Prop} {s : Site T}, CatchForGenericException sub s → ¬ ThrowsForGenericException sub s
) :=
by intro T sub s; exact CWE.catch_and_signal_exclusive

end VulnologyTests.Proofs.ExceptionTypeBreadth
