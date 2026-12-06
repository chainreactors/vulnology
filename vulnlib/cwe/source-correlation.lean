namespace CWE.SourceCorrelation

/-- A decision fixes the claim, purpose, time and fault model. A receipt can
supply the claim directly or supply a comparison outcome actually consumed
for this decision. Independence is relative to compromise of the anchor. -/
structure Model (Decision Receipt : Type) where
  needed : Decision → Prop
  complete : Decision → Prop
  selects : Decision → Receipt → Prop
  uses : Decision → Receipt → Prop
  compared : Decision → Receipt → Receipt → Prop
  applied : Decision → Receipt → Receipt → Prop
  independent : Decision → Receipt → Receipt → Option Bool
  otherDetection : Decision → Receipt → Option Bool
  signatureValid : Decision → Receipt → Option Bool
  unchangedSinceSigning : Decision → Receipt → Option Bool
  accurateAtSource : Decision → Receipt → Option Bool

def Model.supports (m : Model D R) (d : D) (r s : R) : Prop :=
  m.uses d s ∨ (m.compared d r s ∧ m.applied d r s)

def Model.single (m : Model D R) (d : D) (r : R) : Prop :=
  m.selects d r ∧ m.uses d r ∧ (∀ s, m.supports d r s → m.independent d r s = some false) ∧
    m.otherDetection d r = some false

end CWE.SourceCorrelation

namespace CWE

def MissingSourceCorrelation (m : SourceCorrelation.Model D R) (d : D) : Prop :=
  m.needed d ∧ m.complete d ∧ ∃ r, m.single d r

namespace SourceCorrelation

structure Assessment where
  needed : Bool
  complete : Bool
  primaryUsed : Bool
  secondaryUsed : Bool
  compared : Bool
  applied : Bool
  independent : Option Bool
  otherDetection : Option Bool
  signatureValid : Option Bool
  unchangedSinceSigning : Option Bool
  accurateAtSource : Option Bool

def Assessment.model (a : Assessment) : Model Unit Bool where
  needed _ := a.needed = true
  complete _ := a.complete = true
  selects _ r := r = false
  uses _ r := if r = false then a.primaryUsed = true else a.secondaryUsed = true
  compared _ r s := r = false ∧ s = true ∧ a.compared = true
  applied _ r s := r = false ∧ s = true ∧ a.applied = true
  independent _ r s := if r = s then some false else a.independent
  otherDetection _ _ := a.otherDetection
  signatureValid _ _ := a.signatureValid
  unchangedSinceSigning _ _ := a.unchangedSinceSigning
  accurateAtSource _ _ := a.accurateAtSource

theorem Assessment.finding_iff (a : Assessment) : MissingSourceCorrelation a.model () ↔
    a.needed = true ∧ a.complete = true ∧ a.primaryUsed = true ∧
    ((a.secondaryUsed = true ∨ (a.compared = true ∧ a.applied = true)) → a.independent = some false) ∧
    a.otherDetection = some false := by
  simp [MissingSourceCorrelation,Model.single,Model.supports,Assessment.model,Bool.forall_bool,and_assoc]

instance (a : Assessment) : Decidable (MissingSourceCorrelation a.model ()) :=
  decidable_of_iff _ a.finding_iff.symm

def uncorrelated : Assessment := ⟨true,true,true,false,true,false,some true,some false,some true,some true,some false⟩
def corroborated : Assessment := {uncorrelated with applied := true}

theorem signature_alone : uncorrelated.model.signatureValid () false = some true ∧ MissingSourceCorrelation uncorrelated.model () :=
  ⟨rfl,by decide⟩

theorem intact_inaccurate : uncorrelated.model.signatureValid () false = some true ∧
    uncorrelated.model.unchangedSinceSigning () false = some true ∧
    uncorrelated.model.accurateAtSource () false = some false ∧ MissingSourceCorrelation uncorrelated.model () :=
  ⟨rfl,rfl,rfl,by decide⟩

theorem same_signature : uncorrelated.model.signatureValid () false = corroborated.model.signatureValid () false ∧
    MissingSourceCorrelation uncorrelated.model () ∧ ¬ MissingSourceCorrelation corroborated.model () :=
  ⟨rfl,by decide,by decide⟩

end SourceCorrelation
end CWE
