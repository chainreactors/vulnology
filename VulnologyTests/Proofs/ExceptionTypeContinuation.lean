import Vulnology.CWE.ExceptionTypeContinuation

namespace VulnologyTests.Proofs.ExceptionTypeContinuation

theorem case_396_to_705_nominal_route_violates_concrete_cause_policy : (
open CWE CWE.ExceptionType in ∀ {T L : Type} (sub : T → T → Prop) (site : Site T) (cause : T) (d : Option L)
  (policy : Site T → T → Option L → Prop) (route : T → Option L),
  CatchForGenericException sub site → d = route site.nominal →
  (∀ t, policy site cause (route t) → ∃ b ∈ site.bounds, sub t b) →
  IncorrectControlFlowScoping (resumedAt site cause d policy).model ()
) :=
open CWE CWE.ExceptionType in fun _ _ _ _ _ route defect actual contract =>
  broadRoute_implies_incorrectContinuation defect.2 route actual contract

theorem case_396_and_705_general_route_resumes_at_fallback : (
open CWE CWE.ExceptionType in let s : Site Nat := ⟨.handler, 1, [0]⟩
  let policy := fun (_ : Site Nat) (cause : Nat) (next : Option Nat) => next = some cause
  CatchForGenericException Nat.le s ∧ IncorrectControlFlowScoping (resumedAt s 0 (some 1) policy).model ()
) :=
open CWE CWE.ExceptionType in by
  let s : Site Nat := ⟨.handler, 1, [0]⟩
  letI : DecidableRel Nat.le := Nat.decLe
  have defect : CatchForGenericException Nat.le s := by decide
  refine ⟨defect, broadRoute_implies_incorrectContinuation defect.2 some rfl ?_⟩
  intro t routed
  have exactCause : t = 0 := Option.some.inj routed
  exact ⟨0, by decide, exactCause ▸ Nat.le_refl _⟩

theorem case_396_specific_continuation_despite_broad_declaration : (
open CWE CWE.ExceptionType in let s : Site Nat := ⟨.handler, 1, [0]⟩
  let policy := fun (_ : Site Nat) (cause : Nat) (next : Option Nat) => next = some cause
  CatchForGenericException Nat.le s ∧ ¬ IncorrectControlFlowScoping (resumedAt s 0 (some 0) policy).model ()
) :=
open CWE CWE.ExceptionType in by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨by decide, fun wrong => (ControlResume.Observation.incorrect_iff _).mp wrong rfl⟩

theorem case_397_to_705_nominal_route_violates_concrete_cause_policy : (
open CWE CWE.ExceptionType in ∀ {T L : Type} (sub : T → T → Prop) (site : Site T) (cause : T) (d : Option L)
  (policy : Site T → T → Option L → Prop) (route : T → Option L),
  ThrowsForGenericException sub site → d = route site.nominal →
  (∀ t, policy site cause (route t) → ∃ b ∈ site.bounds, sub t b) →
  IncorrectControlFlowScoping (resumedAt site cause d policy).model ()
) :=
open CWE CWE.ExceptionType in fun _ _ _ _ _ route defect actual contract =>
  broadRoute_implies_incorrectContinuation defect.2 route actual contract

theorem case_397_and_705_general_route_resumes_at_fallback : (
open CWE CWE.ExceptionType in let s : Site Nat := ⟨.raiseOperand, 1, [0]⟩
  let policy := fun (_ : Site Nat) (cause : Nat) (next : Option Nat) => next = some cause
  ThrowsForGenericException Nat.le s ∧ IncorrectControlFlowScoping (resumedAt s 0 (some 1) policy).model ()
) :=
open CWE CWE.ExceptionType in by
  let s : Site Nat := ⟨.raiseOperand, 1, [0]⟩
  letI : DecidableRel Nat.le := Nat.decLe
  have defect : ThrowsForGenericException Nat.le s := by decide
  refine ⟨defect, broadRoute_implies_incorrectContinuation defect.2 some rfl ?_⟩
  intro t routed
  have exactCause : t = 0 := Option.some.inj routed
  exact ⟨0, by decide, exactCause ▸ Nat.le_refl _⟩

theorem case_397_specific_continuation_despite_broad_declaration : (
open CWE CWE.ExceptionType in let s : Site Nat := ⟨.throwsClause, 1, [0]⟩
  let policy := fun (_ : Site Nat) (cause : Nat) (next : Option Nat) => next = some cause
  ThrowsForGenericException Nat.le s ∧ ¬ IncorrectControlFlowScoping (resumedAt s 0 (some 0) policy).model ()
) :=
open CWE CWE.ExceptionType in by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨by decide, fun wrong => (ControlResume.Observation.incorrect_iff _).mp wrong rfl⟩

end VulnologyTests.Proofs.ExceptionTypeContinuation
