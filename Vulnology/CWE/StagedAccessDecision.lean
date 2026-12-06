import Vulnology.CWE.SingleFactorDecision
import Vulnology.CWE.PrimaryPasswordAuthentication

namespace CWE.StagedAccessDecision

open AuthenticationMethodUse (Role)

abbrev Answers := Role → Bool
abbrev Gate := Bool → Answers → Bool

def answers (primary additional : Bool) : Answers
  | .primary => primary
  | .additional => additional

structure Workload where
  weight : Bool → Nat
  nonempty : 0 < weight false + weight true

/-- The Boolean case is the operation's independently selected step-up mode.
For this policy a mode is substantial when it carries a strict majority of the
security workload's approved weight. Both verifier answers remain free inside
each mode, whatever their individual success rates. -/
def majority (workload : Workload) (cases : Bool → Prop) : Prop :=
  ∃ mode, workload.weight (!mode) < workload.weight mode ∧ cases = (· = mode)

def review (run : Gate) (workload : Workload) : AccessDecision Unit Bool Role Bool Unit where
  inputs := {
    inScope := fun _ => True
    reached := fun _ => True
    actual := fun _ => answers true true
    feasible := fun _ _ => True
    check := fun site v => some (run site.2 v)
    canSupply := fun _ _ => False }
  restrictedTarget _ := some ()
  factor _ _ := some .condition
  substantial _ := majority workload

abbrev primaryOnly : Gate := fun _ v => v .primary
abbrev both : Gate := fun _ v => v .primary && v .additional
def stepUp : Gate := fun mode v => if mode then both mode v else primaryOnly mode v

private theorem primary_determines {run : Gate} (workload : Workload) {mode}
    (usesPrimary : ∀ v, run mode v = v .primary) :
    (review run workload).determines () mode .primary id := by
  refine ⟨⟨trivial, trivial, trivial⟩, ⟨answers true true, answers false true, trivial, trivial,
    ?_, congrArg some (usesPrimary _), congrArg some (usesPrimary _)⟩, fun v _ => congrArg some (usesPrimary v)⟩
  intro f h
  cases f <;> simp_all [answers]

private theorem both_not_determined {run : Gate} (workload : Workload) {mode}
    (usesBoth : ∀ v, run mode v = both mode v) (field : Role) (answer : Bool → Bool) :
    ¬ (review run workload).determines () mode field answer := by
  intro h
  have bound (v : Answers) : both mode v = answer (v field) :=
    (usesBoth v).symm.trans (Option.some.inj (h.2.2 v trivial))
  have grant := bound (answers true true)
  cases field with
  | primary =>
    have deny := bound (answers true false)
    simp_all [both, answers]
  | additional =>
    have deny := bound (answers false true)
    simp_all [both, answers]

theorem primary_on_reviewed_cases {run : Gate} (workload : Workload) (cases : Bool → Prop)
    (inhabited : ∃ mode, cases mode) (covered : (∀ mode, cases mode) ∨ majority workload cases)
    (sole : ∀ mode, cases mode → ∀ v, run mode v = v .primary) :
    RelianceOnSingleFactorInSecurityDecision (review run workload) () () := by
  refine ⟨rfl, Role.primary, .condition, rfl, ?_⟩
  rcases covered with allModes | prevalent
  · exact Or.inl ⟨inhabited.imp (fun _ _ => trivial), id,
      fun mode _ => primary_determines workload (sole mode (allModes mode))⟩
  · exact Or.inr ⟨cases, prevalent, inhabited, id, fun mode member => primary_determines workload (sole mode member)⟩

theorem primary_exclusive (workload : Workload) :
    RelianceOnSingleFactorInSecurityDecision (review primaryOnly workload) () () :=
  primary_on_reviewed_cases workload (fun _ => True) ⟨false, trivial⟩ (Or.inl (fun _ => trivial))
    (fun _ _ _ => rfl)

theorem both_required (workload : Workload) :
    ¬ RelianceOnSingleFactorInSecurityDecision (review both workload) () () := by
  rintro ⟨_, field, _, _, reliance⟩
  obtain ⟨c, answer, determines⟩ := AccessDecision.determining_case reliance
  exact both_not_determined workload (fun _ => rfl) field answer determines

theorem step_up_not_exclusive (workload : Workload) (field : Role) :
    ¬ (review stepUp workload).decidesOn () field (fun _ => True) := by
  rintro ⟨_, answer, covers⟩
  exact both_not_determined workload (mode := true) (fun _ => rfl) field answer (covers true trivial)

theorem predominant_iff (workload : Workload) :
    RelianceOnSingleFactorInSecurityDecision (review stepUp workload) () () ↔ workload.weight true < workload.weight false := by
  constructor
  · rintro ⟨_, field, _, _, full | ⟨_, ⟨mode, large, rfl⟩, _, answer, covers⟩⟩
    · exact False.elim (step_up_not_exclusive _ _ full)
    · cases mode with
      | false => exact large
      | true => exact False.elim (both_not_determined workload (mode := true) (fun _ => rfl) field answer (covers true rfl))
  · intro more
    refine ⟨rfl, Role.primary, .condition, rfl, Or.inr
      ⟨(· = false), ⟨false, more, rfl⟩, ⟨false, rfl⟩, id, ?_⟩⟩
    rintro _ rfl
    exact primary_determines workload (fun _ => rfl)

end CWE.StagedAccessDecision
