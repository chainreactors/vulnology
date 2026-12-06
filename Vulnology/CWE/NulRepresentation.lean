import Vulnology.CWE.ObservedSpecialElements

namespace CWE.NulRepresentation

/-- The endpoints identify both the component and the representation at this occurrence.
An observation identifies the original zero whose handling affected this particular outcome. -/
structure Crossing (I W M C F : Type) where
  effects : ObservedSpecialElements I W M Nat
  source : I → List Nat
  sender : I → C × F
  receiver : I → C × F

end CWE.NulRepresentation

namespace CWE

variable {I W M C F : Type}

abbrev NullByteInteractionError (m : NulRepresentation.Crossing I W M C F) (i : I) : Prop :=
  m.effects.Failure (fun input pos => (m.source input)[pos]? = some 0 ∧ m.sender input ≠ m.receiver input) i

namespace NulRepresentation

/-- This bounded projection measures data length in one reviewed unit. The general
definition can compare arbitrary results, including a rejected interpretation. -/
structure Assessment where
  sender : String × String
  receiver : String × String
  source : List Nat
  position : Option Nat
  transferred : Bool
  attributed : Bool
  intended : Option Nat
  actual : Option Nat

def Assessment.model (a : Assessment) : Crossing Unit Unit Nat String String where
  effects := {
    elements := {
      flow := ⟨fun _ => True,fun _ _ => a.transferred = true,fun _ o => o = a.actual,fun _ v => some v = a.intended⟩
      received _ := True
      externallyInfluenced _ := False
      constructed _ := a.transferred = true
      special _ _ := a.attributed = true
      intended _ o := o = a.intended }
    observes _ _ _ p := a.position = some p }
  source _ := a.source
  sender _ := a.sender
  receiver _ := a.receiver

theorem Assessment.defect_iff (a : Assessment) : NullByteInteractionError a.model () ↔
    a.transferred = true ∧ a.attributed = true ∧ a.actual ≠ a.intended ∧
    a.position.any (fun p => a.source[p]? == some 0) = true ∧ a.sender ≠ a.receiver := by
  cases hp : a.position <;>
    simp [NullByteInteractionError,ObservedSpecialElements.Failure,SpecialElementChange,Assessment.model,hp,and_assoc]

instance (a : Assessment) : Decidable (NullByteInteractionError a.model ()) :=
  decidable_of_iff _ a.defect_iff.symm

def changed : Assessment :=
  ⟨("writer","counted"),("reader","terminated"),[65,0,66],some 1,true,true,some 3,some 1⟩

theorem source_nul {m : Crossing I W M C F} {i} (h : NullByteInteractionError m i) : 0 ∈ m.source i := by
  rcases h with ⟨_,_,_,_,pos,_,_,zero,_⟩
  exact List.mem_of_getElem? zero

end NulRepresentation
end CWE
