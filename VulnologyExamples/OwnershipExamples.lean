import Vulnology.CWE.OwnershipModel

namespace CWE.OwnershipExamples

inductive Operation where
  | assign
  | verify
  deriving DecidableEq

structure Request where
  operation : Operation
  expected : Nat
  before : Option Nat
  deriving DecidableEq

structure Result where
  owner : Option Nat
  check : Option Bool
  deriving DecidableEq

def resultingOwner (request : Request) : Option Nat :=
  match request.operation with
  | .assign => some request.expected
  | .verify => request.before

def repaired (request : Request) : Result :=
  let owner := resultingOwner request
  ⟨owner, some (decide (owner = some request.expected))⟩

def wrongAssignment (request : Request) : Result :=
  let owner := match request.operation with
    | .assign => some (request.expected + 1)
    | .verify => request.before
  ⟨owner, some (decide (owner = some request.expected))⟩

def unchecked (request : Request) : Result := ⟨resultingOwner request, none⟩

def blindlyAccept (request : Request) : Result := ⟨resultingOwner request, some true⟩

def alwaysReject (request : Request) : Result := ⟨resultingOwner request, some false⟩

abbrev ownership (run : Request → Result) : OwnershipManagement Request Nat Unit where
  inScope := fun _ => True
  reached := fun _ => True
  target := fun _ => ()
  assigned := fun request => request.operation = .assign
  allowed := fun request _ entity => entity = request.expected
  required := fun request _ entity => entity = request.expected
  mustHaveOwner := fun _ _ => True
  actual := fun request _ entity => (run request).owner = some entity
  verificationRequired := fun _ => True
  check := fun request => (run request).check

abbrev critical (run : Request → Result) : CriticalOwnership Request Nat Unit where
  management := ownership run
  critical := fun _ => True

theorem proper_iff {run request} :
    (ownership run).Proper request ↔ (run request).owner = some request.expected := by
  constructor
  · intro proper
    exact proper.2.1 request.expected rfl
  · intro owner
    refine ⟨?_, ?_, ?_⟩
    · intro entity actual
      exact (Option.some.inj (actual.symm.trans owner))
    · intro entity required
      exact required ▸ owner
    · intro _
      exact ⟨request.expected, owner⟩

theorem repaired_correct_check (request) :
    Decision.Correct ((ownership repaired).Proper request) ((ownership repaired).check request) :=
  ⟨decide (resultingOwner request = some request.expected), rfl,
    decide_eq_true_iff.trans (proper_iff (run := repaired) (request := request)).symm⟩

theorem repaired_correct_assignment (request) (assigned : (ownership repaired).assigned request) :
    (ownership repaired).Proper request := by
  apply proper_iff.mpr
  simp [repaired, resultingOwner, show request.operation = .assign from assigned]

theorem repaired_excludes_282 (request) : ¬ ImproperOwnershipManagement (ownership repaired) request :=
  correctOwnershipManagement_excludes_defect (repaired_correct_assignment request)
    (fun _ => repaired_correct_check request)

theorem repaired_excludes_283 (request) : ¬ UnverifiedOwnership (critical repaired) request :=
  correctOwnershipVerification_excludes_unverified (repaired_correct_check request)

abbrev assignmentRequest : Request := ⟨.assign, 7, some 9⟩
abbrev wrongExisting : Request := ⟨.verify, 7, some 9⟩
abbrev correctExisting : Request := ⟨.verify, 7, some 7⟩

theorem wrong_assignment_detected :
    ImproperOwnershipManagement (ownership wrongAssignment) assignmentRequest ∧
      ¬ UnverifiedOwnership (critical wrongAssignment) assignmentRequest := by
  constructor
  · refine ⟨trivial, trivial, Or.inl ⟨rfl, ?_⟩⟩
    intro proper
    have impossible := proper_iff.mp proper
    cases impossible
  · apply correctOwnershipVerification_excludes_unverified
    exact ⟨false, rfl, by simp [Decision.Agrees, proper_iff, wrongAssignment, assignmentRequest]⟩

theorem wrong_existing_rejected :
    ¬ ImproperOwnershipManagement (ownership repaired) wrongExisting ∧
      (repaired wrongExisting).check = some false :=
  ⟨repaired_excludes_282 _, rfl⟩

theorem absent_owner_rejected :
    ¬ ImproperOwnershipManagement (ownership repaired) ⟨.verify, 7, none⟩ ∧
      (repaired ⟨.verify, 7, none⟩).check = some false :=
  ⟨repaired_excludes_282 _, rfl⟩

theorem correct_owner_unchecked : UnverifiedOwnership (critical unchecked) correctExisting :=
  ⟨trivial, trivial, trivial, trivial, Decision.absent_not_correct _⟩

theorem unchecked_assignment : ImproperOwnershipManagement (ownership unchecked) assignmentRequest :=
  unverifiedOwnership_implies_improperManagement (m := critical unchecked) (event := assignmentRequest)
    ⟨trivial, trivial, trivial, trivial, Decision.absent_not_correct _⟩

theorem wrong_owner_accepted : UnverifiedOwnership (critical blindlyAccept) wrongExisting := by
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  intro correct
  have impossible := proper_iff.mp (Decision.accepted_implies_property correct rfl)
  cases impossible

theorem correct_owner_rejected : UnverifiedOwnership (critical alwaysReject) correctExisting := by
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  intro correct
  exact Decision.rejected_implies_not_property correct rfl (proper_iff.mpr rfl)

theorem optional_verification :
    ¬ ImproperOwnershipManagement
      { ownership unchecked with verificationRequired := fun _ => False } correctExisting := by
  rintro ⟨_, _, (⟨impossible, _⟩ | ⟨impossible, _⟩)⟩
  · cases impossible
  · exact impossible

theorem noncritical_not_283 (request) :
    ¬ UnverifiedOwnership { critical unchecked with critical := fun _ => False } request :=
  fun h => h.2.2.1

theorem unreached_not_282 (request) :
    ¬ ImproperOwnershipManagement { ownership unchecked with reached := fun _ => False } request :=
  fun h => h.2.1

theorem outside_scope_not_282 (request) :
    ¬ ImproperOwnershipManagement { ownership unchecked with inScope := fun _ => False } request :=
  fun h => h.1

abbrev jointOwners : OwnershipManagement Unit Nat Unit where
  inScope := fun _ => True
  reached := fun _ => True
  target := fun _ => ()
  assigned := fun _ => True
  allowed := fun _ _ entity => entity = 0 ∨ entity = 1
  required := fun _ _ entity => entity = 0
  mustHaveOwner := fun _ _ => True
  actual := fun _ _ entity => entity = 0 ∨ entity = 1
  verificationRequired := fun _ => True
  check := fun _ => some true

theorem multiple_owners_proper : jointOwners.Proper () :=
  ⟨fun _ h => h, fun _ h => Or.inl h, fun _ => ⟨0, Or.inl rfl⟩⟩

theorem alternative_owner_proper :
    (show OwnershipManagement Unit Nat Unit from
      { jointOwners with required := fun _ _ _ => False, actual := fun _ _ entity => entity = 1 }).Proper () :=
  ⟨fun _ h => Or.inr h, fun _ h => h.elim, fun _ => ⟨1, rfl⟩⟩

theorem missing_required_joint_owner :
    ¬ (show OwnershipManagement Unit Nat Unit from
      { jointOwners with actual := fun _ _ entity => entity = 1 }).Proper () := by
  intro proper
  have impossible : (0 : Nat) = 1 := proper.2.1 0 rfl
  cases impossible

end CWE.OwnershipExamples
