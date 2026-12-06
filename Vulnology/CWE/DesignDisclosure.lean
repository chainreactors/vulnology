import Vulnology.CWE.ProtectionMechanism

namespace CWE

/-- The context fixes the product, subject, credentials, path and other
conditions. A disclosure only adds a specified fact to the subject's knowledge. -/
structure DesignKnowledge (Context Detail : Type) where
  context : Context
  known : Detail → Bool

def DesignKnowledge.disclose [DecidableEq D] (w : DesignKnowledge P D) (d : D) : DesignKnowledge P D :=
  {w with known := fun q => if q = d then true else w.known q}

inductive DesignInformation where | algorithm | keyData | privateCredential | unrelated
  deriving DecidableEq

def DesignInformation.partOfDesign : DesignInformation → Bool
  | .algorithm | .keyData => true
  | .privateCredential | .unrelated => false

structure DesignDisclosure (P T C D : Type) where
  protection : Protection (DesignKnowledge P D) T C
  role : C → D → DesignInformation
  feasible : DesignKnowledge P D → D → Prop

/-- For this control and threat, learning the algorithm or design-defining
information suffices to turn an effective mechanism into an ineffective one.
A detail can identify a complete published specification or relevant bundle. -/
structure RelianceOnSecurityThroughObscurity [DecidableEq D] (m : DesignDisclosure P T C D)
    (w : DesignKnowledge P D) (threat : T) (control : C) (detail : D) : Prop where
  designDetail : (m.role control detail).partOfDesign = true
  previouslyUnknown : w.known detail = false
  possible : m.feasible w detail
  designated : m.protection.definedFor control threat
  usedBefore : m.protection.applied control w
  usedAfter : m.protection.applied control (w.disclose detail)
  protectedBefore : m.protection.sufficient control w threat
  lostAfter : ¬ m.protection.sufficient control (w.disclose detail) threat

namespace DesignDisclosure

variable {P T C D : Type} [DecidableEq D] {m : DesignDisclosure P T C D} {w : DesignKnowledge P D} {t : T} {c : C} {d : D}

theorem same_context (w : DesignKnowledge P D) (d : D) :
    (w.disclose d).context = w.context ∧ (w.disclose d).known d = true ∧ ∀ q ≠ d, (w.disclose d).known q = w.known q := by
  refine ⟨rfl,by simp [DesignKnowledge.disclose],?_⟩
  intro q other
  simp [DesignKnowledge.disclose,other]

theorem not_design (other : (m.role c d).partOfDesign = false) : ¬ RelianceOnSecurityThroughObscurity m w t c d :=
  fun bad => Bool.noConfusion (other.symm.trans bad.designDetail)

theorem baseline_failed (absent : ¬ m.protection.sufficient c w t) : ¬ RelianceOnSecurityThroughObscurity m w t c d :=
  fun bad => absent bad.protectedBefore

theorem retained (adequate : m.protection.sufficient c (w.disclose d) t) : ¬ RelianceOnSecurityThroughObscurity m w t c d :=
  fun bad => bad.lostAfter adequate

theorem to_protection (bad : RelianceOnSecurityThroughObscurity m w t c d)
    (required : m.protection.required (w.disclose d) t)
    (noAlternative : ∀ other, other ≠ c → m.protection.definedFor other t → m.protection.applied other (w.disclose d) →
      ¬ m.protection.sufficient other (w.disclose d) t) : ProtectionMechanismFailure m.protection (w.disclose d) t := by
  apply (Protection.insufficient required ⟨c,bad.designated,bad.usedAfter⟩ ?_).2
  intro other declared applied
  by_cases same : other = c
  · exact same ▸ bad.lostAfter
  · exact noAlternative other same declared applied

end DesignDisclosure
end CWE
