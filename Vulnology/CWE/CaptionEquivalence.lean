import Vulnology.CWE.EquivalentSpecialElements

namespace CWE.EquivalentElements.Captions

inductive Face where
  | strong | emphasis
  deriving DecidableEq

structure Caption where
  spelling : String
  baseline : Option Face
  output : String
  after : Option Face
  visible : String
  literalRequired : Bool
  userSupplied : Option Bool

def Caption.acceptable (c : Caption) : Prop :=
  c.literalRequired = false ∨ (c.after = none ∧ c.visible = c.spelling)

instance (c : Caption) : Decidable c.acceptable := by
  unfold Caption.acceptable
  infer_instance

structure Pair where
  first : Caption
  second : Caption

def Pair.atSide (p : Pair) (side : Bool) := if side then p.second else p.first

def Pair.model (p : Pair) : EquivalentElements Bool String (Option Face) String Unit Face where
  filter := {
    elements := {
      flow := {
        inScope _ := True
        produced s w := w = (p.atSide s).output
        interpret w outcome := ∃ s, w = (p.atSide s).output ∧ outcome = some (p.atSide s).after
        acceptable s _ := (p.atSide s).acceptable }
      received _ := True
      externallyInfluenced s := (p.atSide s).userSupplied = some true
      constructed _ := True
      special s w := w = (p.atSide s).output ∧ (p.atSide s).after.isSome = true
      intended s _ := (p.atSide s).acceptable }
    contributes s k := k = (p.atSide s).spelling ∧ (p.atSide s).userSupplied = some true
    dataOnly s k := k = (p.atSide s).spelling ∧ (p.atSide s).literalRequired = true
    canControl s k w := k = (p.atSide s).spelling ∧ w = (p.atSide s).output ∧ (p.atSide s).after.isSome = true }
  context _ := ()
  baseline s k := if k = (p.atSide s).spelling then (p.atSide s).baseline else none
  acceptable s _ _ := (p.atSide s).acceptable

def Pair.violation (p : Pair) : Prop :=
  ImproperNeutralizationOfEquivalentSpecialElements p.model (false,p.first.spelling) (true,p.second.spelling)

theorem Pair.characterization (p : Pair) : p.violation ↔
    p.first.spelling ≠ p.second.spelling ∧ p.first.baseline.isSome = true ∧ p.first.baseline = p.second.baseline ∧
    (((p.first.acceptable ∧ ¬ p.first.after.isSome = true) ∧ (¬ p.second.acceptable ∧ p.second.after.isSome = true)) ∨
     ((p.second.acceptable ∧ ¬ p.second.after.isSome = true) ∧ (¬ p.first.acceptable ∧ p.first.after.isSome = true))) := by
  simp [Pair.violation,ImproperNeutralizationOfEquivalentSpecialElements,EquivalentElements.handled,
    EquivalentElements.missed,EquivalentElements.produced,Pair.model,Pair.atSide]

instance (p : Pair) : Decidable p.violation := decidable_of_iff _ p.characterization.symm

end CWE.EquivalentElements.Captions
