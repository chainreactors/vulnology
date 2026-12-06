import Vulnology.Theories.Material
import Vulnology.CWE.AuthorizationRules

/-! A component and operation identify the Android admission point under
review. Policy intent, effective capability and the check used by a particular
authorization layer are separate observations. -/
namespace CWE.Android

inductive Kind where | activity | service | receiver | provider
  deriving DecidableEq, BEq, Lean.FromJson

inductive Operation where | launch | readData | writeData
  deriving DecidableEq, BEq, Lean.FromJson

def Kind.supports (kind : Kind) (op : Operation) : Bool :=
  match kind, op with
  | .provider, .readData | .provider, .writeData => true
  | .provider, .launch => false
  | _, .launch => true
  | _, _ => false

structure Component (Name App : Type) where
  name : Name
  owner : App
  kind : Kind

structure Admission (Name App : Type) where
  component : Component Name App
  caller : App
  operation : Operation
  exported : Bool
  allowed : Bool
  intended : Bool

variable {N A : Type}

abbrev _root_.CWE.ImproperExportOfAndroidComponents (e : Admission N A) : Prop :=
  e.caller ≠ e.component.owner ∧ e.component.kind.supports e.operation = true ∧
    e.exported = true ∧ e.allowed = true ∧ e.intended = false

instance [DecidableEq A] (e : Admission N A) : Decidable (ImproperExportOfAndroidComponents e) := by
  unfold ImproperExportOfAndroidComponents
  infer_instance

def Admission.authorization (e : Admission N A) (checked : Option Bool) : Authorization Unit where
  access := ⟨fun _ => True, fun _ => e.intended = true, fun _ => e.intended = true, fun _ => e.allowed = true⟩
  required _ := True
  check _ := checked

theorem to_285 {e : Admission N A} (bad : ImproperExportOfAndroidComponents e) {check : Option Bool}
    (sameGate : check = none ∨ check = some true) : ImproperAuthorization (e.authorization check) () := by
  refine ⟨⟨trivial,trivial⟩, ?_⟩
  rintro ⟨d, recorded, correct⟩
  change check = some d at recorded
  rcases sameGate with absent | allowed
  · rw [absent] at recorded; cases recorded
  · rw [allowed] at recorded
    have denied := bad.2.2.2.2
    cases Option.some.inj recorded
    exact Bool.noConfusion (denied.symm.trans (correct.mp rfl))

theorem denial_without_285 {e : Admission N A} (bad : ImproperExportOfAndroidComponents e) :
    ImproperExportOfAndroidComponents e ∧ ¬ ImproperAuthorization (e.authorization (some false)) () := by
  refine ⟨bad, correctAuthorization_excludes_improperAuthorization ⟨false,rfl,?_⟩⟩
  change false = true ↔ e.intended = true
  rw [bad.2.2.2.2]

theorem declared_only {e : Admission N A} (restricted : e.allowed = false) :
    ¬ ImproperExportOfAndroidComponents e := fun h => Bool.noConfusion (restricted.symm.trans h.2.2.2.1)

end CWE.Android
