import Vulnology.Mod.PrivilegeDropCheck

namespace CWE.PrivilegeDropExamples

inductive Capability where
  | read
  | administrator
  | network
  deriving DecidableEq

structure State where
  administrator : Bool
  network : Bool
  deriving DecidableEq

structure Attempt where
  occurred : Bool
  post : State
  deriving DecidableEq

def unchecked (_ : State) : Option Bool := none

def administratorOnly (state : State) : Option Bool := some (!state.administrator)

def repaired (state : State) : Option Bool :=
  some (decide (state.administrator = false ∧ state.network = false))

abbrev drops (check : State → Option Bool) : PrivilegeDropCheck Attempt Capability where
  inScope := fun _ => True
  attempted := fun attempt => attempt.occurred = true
  expected := fun _ capability => capability = .read
  actual := fun attempt capability => capability = .read ∨
    (capability = .administrator ∧ attempt.post.administrator = true) ∨
      (capability = .network ∧ attempt.post.network = true)
  check := fun attempt => check attempt.post

theorem success_iff {check attempt} :
    (drops check).Succeeded attempt ↔
      attempt.post.administrator = false ∧ attempt.post.network = false := by
  constructor
  · intro succeeded
    have admin := succeeded .administrator
    have network := succeeded .network
    simp only [drops] at admin network
    cases hAdmin : attempt.post.administrator <;> cases hNetwork : attempt.post.network <;>
      simp_all
  · rintro ⟨admin, network⟩ capability
    cases capability <;> simp [drops, admin, network]

theorem repaired_correct (attempt) :
    Decision.Correct ((drops repaired).Succeeded attempt) ((drops repaired).check attempt) := by
  refine ⟨decide (attempt.post.administrator = false ∧ attempt.post.network = false), rfl, ?_⟩
  exact decide_eq_true_iff.trans success_iff.symm

theorem repaired_excludes_drop_defect (attempt) : ¬ ImproperPrivilegeDropCheck (drops repaired) attempt :=
  correctPrivilegeDropCheck_excludes_defect (repaired_correct attempt)

theorem unchecked_success_still_defective :
    ImproperPrivilegeDropCheck (drops unchecked) ⟨true, ⟨false, false⟩⟩ :=
  ⟨trivial, rfl, Decision.absent_not_correct _⟩

theorem unchecked_failed_drop :
    ImproperPrivilegeDropCheck (drops unchecked) ⟨true, ⟨true, true⟩⟩ :=
  ⟨trivial, rfl, Decision.absent_not_correct _⟩

theorem supplementary_privilege_retained :
    ImproperPrivilegeDropCheck (drops administratorOnly) ⟨true, ⟨false, true⟩⟩ := by
  refine ⟨trivial, rfl, ?_⟩
  intro correct
  have succeeded := Decision.accepted_implies_property correct rfl
  have impossible := success_iff.mp succeeded
  cases impossible.2

theorem supplementary_privilege_not_success :
    ¬ (drops administratorOnly).Succeeded ⟨true, ⟨false, true⟩⟩ := by
  intro succeeded
  have impossible := success_iff.mp succeeded
  cases impossible.2

theorem false_failure_is_also_wrong :
    ImproperPrivilegeDropCheck (drops (fun _ => some false)) ⟨true, ⟨false, false⟩⟩ := by
  refine ⟨trivial, rfl, ?_⟩
  intro correct
  exact Decision.rejected_implies_not_property correct rfl (success_iff.mpr ⟨rfl, rfl⟩)

theorem correct_failure_detection :
    ¬ ImproperPrivilegeDropCheck (drops repaired) ⟨true, ⟨true, true⟩⟩ :=
  repaired_excludes_drop_defect _

theorem no_attempt_no_check_defect (state) :
    ¬ ImproperPrivilegeDropCheck (drops unchecked) ⟨false, state⟩ := by
  rintro ⟨_, impossible, _⟩
  cases impossible

theorem outside_scope_no_check_defect (attempt) :
    ¬ ImproperPrivilegeDropCheck { drops unchecked with inScope := fun _ => False } attempt :=
  fun h => h.1

end CWE.PrivilegeDropExamples
