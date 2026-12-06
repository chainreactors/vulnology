import Vulnology.CWE.Decision
import Vulnology.CWE.CWE862MissingAuthorization

/-! CWE-863, Class. A performed check disagrees with approved entitlement.
Both incorrect allowance and incorrect denial are represented. -/
namespace CWE

abbrev IncorrectAuthorization (a : Authorization α) (request : α) : Prop :=
  a.Applies request ∧ ∃ decision,
    a.check request = some decision ∧ ¬ a.DecisionCorrect request decision

theorem incorrectAuthorization_implies_improperAuthorization
    {a : Authorization α} {request : α} (h : IncorrectAuthorization a request) :
    ImproperAuthorization a request := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨decision, present, incorrect⟩
  rintro ⟨other, same, correct⟩
  have equal : decision = other := Option.some.inj (present.symm.trans same)
  exact incorrect (equal ▸ correct)

theorem improperAuthorization_iff_missing_or_incorrect
    {a : Authorization α} {request : α} :
    ImproperAuthorization a request ↔
      MissingAuthorization a request ∨ IncorrectAuthorization a request := by
  have split := Decision.incorrect_iff_absent_or_wrong
    (a.access.intended request) (a.check request)
  constructor
  · rintro ⟨applies, incorrect⟩
    rcases split.mp incorrect with absent | wrong
    · exact Or.inl ⟨applies, absent⟩
    · exact Or.inr ⟨applies, wrong⟩
  · rintro (missing | incorrect)
    · exact missingAuthorization_implies_improperAuthorization missing
    · exact incorrectAuthorization_implies_improperAuthorization incorrect

/-- Exclusivity holds for ONE check occurrence. A product may have defects of
both kinds at different requests, sites, states or times. -/
theorem missing_and_incorrect_exclusive_at_same_check
    {a : Authorization α} {request : α} (missing : MissingAuthorization a request) :
    ¬ IncorrectAuthorization a request := by
  rintro ⟨_, decision, present, _⟩
  rw [missing.2] at present
  cases present

theorem incorrectAllowance_implies_improperAccessControl
    {a : Authorization α} {request : α} (h : IncorrectAuthorization a request)
    (allows : a.check request = some true)
    (enforced : a.check request = some true → a.access.effective request) :
    ImproperAccessControl a.access request := by
  rcases h.2 with ⟨decision, present, incorrect⟩
  have equal : decision = true := Option.some.inj (present.symm.trans allows)
  have unauthorized : ¬ a.access.intended request := by
    intro permitted
    exact incorrect ⟨fun _ => permitted, fun _ => equal⟩
  exact unauthorizedAccess_implies_improperAccessControl
    ⟨h.1.1, unauthorized, enforced allows⟩

end CWE
