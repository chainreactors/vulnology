import Vulnology.CWE.DesignDisclosure

namespace CWE.DesignDisclosure

inductive Control where | specimen | independent
  deriving DecidableEq

/-- Independent duties and deployment facts for a two-control review. The
second control, when installed, is independently sufficient for this threat. -/
structure Review where
  required : Bool
  specimenUsed : Bool
  canLearn : Bool
  independentUsed : Bool

abbrev Reader := DesignKnowledge Bool DesignInformation
abbrev Assessment := Reader → Bool

def Review.model (s : Review) (retains : Assessment) : DesignDisclosure Bool Unit Control DesignInformation where
  protection := {
    required _ _ := s.required = true
    definedFor _ _ := True
    applied c _ := match c with | .specimen => s.specimenUsed = true | .independent => s.independentUsed = true
    sufficient c w _ := match c with | .specimen => retains w = true | .independent => True }
  role c d := match c with | .specimen => d | .independent => .unrelated
  feasible _ _ := s.canLearn = true

def reader (personalCard algorithm keyData : Bool) : Reader := ⟨personalCard,fun detail => match detail with
  | .algorithm => algorithm | .keyData => keyData | .privateCredential | .unrelated => false⟩

theorem Review.specimen_iff (s : Review) (retains : Assessment) (w : Reader) (d : DesignInformation) :
    RelianceOnSecurityThroughObscurity (s.model retains) w () .specimen d ↔
      d.partOfDesign = true ∧ w.known d = false ∧ s.canLearn = true ∧ s.specimenUsed = true ∧
        retains w = true ∧ retains (w.disclose d) = false := by
  constructor
  · intro h
    exact ⟨h.designDetail,h.previouslyUnknown,h.possible,h.usedBefore,h.protectedBefore,Bool.eq_false_iff.mpr h.lostAfter⟩
  · rintro ⟨design,unknown,possible,used,before,after⟩
    exact ⟨design,unknown,possible,trivial,used,used,before,Bool.eq_false_iff.mp after⟩

theorem Review.coverage_iff (s : Review) (retains : Assessment) (w : Reader) :
    ProtectionMechanismFailure (s.model retains).protection w () ↔
      s.required = true ∧ s.independentUsed = false ∧ ¬ (s.specimenUsed = true ∧ retains w = true) := by
  constructor
  · rintro ⟨required,uncovered⟩
    refine ⟨required,Bool.eq_false_iff.mpr (fun used => uncovered ⟨.independent,trivial,used,trivial⟩),?_⟩
    exact fun ⟨used,adequate⟩ => uncovered ⟨.specimen,trivial,used,adequate⟩
  · rintro ⟨required,independent,short⟩
    refine ⟨required,?_⟩
    rintro ⟨c,_,used,adequate⟩
    cases c with
    | specimen => exact short ⟨used,adequate⟩
    | independent => exact (Bool.eq_false_iff.mp independent) used

namespace Examples

def specimen : Assessment := fun w => !w.known .algorithm
def equipped : Review := ⟨true,true,true,true⟩
def initial : Reader := reader false false false

theorem relies : RelianceOnSecurityThroughObscurity (equipped.model specimen) initial () .specimen .algorithm :=
  (Review.specimen_iff _ _ _ _).mpr (by decide)

theorem independent_covers : ¬ ProtectionMechanismFailure (equipped.model specimen).protection (initial.disclose .algorithm) () := by
  rw [Review.coverage_iff]
  decide

end Examples
end CWE.DesignDisclosure
