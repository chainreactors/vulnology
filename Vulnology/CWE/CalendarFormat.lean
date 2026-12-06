import Vulnology.CWE.FormatOperand

namespace CWE.FormatOperand.Calendar

inductive Origin where
  | request | managedCatalogue | product
  deriving DecidableEq

def Origin.external : Origin → Bool
  | .request | .managedCatalogue => true
  | .product => false

inductive Callee where | strftime | label deriving DecidableEq
inductive Value where | text (s : String) | day (fields : List Int) deriving DecidableEq

def Value.text? : Value → Option String
  | .text s => some s
  | .day _ => none

structure Argument where
  value : Value
  source : Option Origin
  deriving DecidableEq

structure Frame where
  callee : Callee
  pattern : Argument
  date : Argument

structure Observation where
  frame : Option Frame
  returned : String

def Observation.model (e : Observation) : FormatOperand Unit Callee Argument Unit String Origin where
  use := {
    contract := {
      admissible _ _ := True
      environment _ _ _ := True
      executes _ _ _ result := result = e.returned
      safe _ _ _ _ := True }
    inScope _ := True
    invokes _ f args _ result := ∃ frame, e.frame = some frame ∧ f = frame.callee ∧
      args = [frame.pattern,frame.date] ∧ result = e.returned }
  formatSlot f slot := f = .strftime ∧ slot = 0
  asString arg := arg.value.text?
  originates _ _ _ arg src := arg.source = some src
  external _ src := src.external = true

def Observation.violation (e : Observation) := UseOfExternallyControlledFormatString e.model ()

theorem Observation.characterization (e : Observation) : e.violation ↔
    e.frame.any (fun f => f.callee == .strftime && (f.pattern.value.text?.isSome && f.pattern.source.any Origin.external)) = true := by
  constructor
  · rintro ⟨b,⟨_,f,args,_,result,⟨⟨fr,frame,callee,arguments,_⟩,_,_⟩,_,⟨api,slot⟩,position,textual,src⟩,external⟩
    rw [slot,arguments] at position
    have matchArg : fr.pattern = b.argument := Option.some.inj position
    have source : fr.pattern.source = some b.source := matchArg ▸ src
    have target : fr.callee = .strftime := callee ▸ api
    have text : fr.pattern.value.text?.isSome = true := matchArg ▸ textual
    simp [frame,target,text,source,show b.source.external = true from external]
  · intro h
    cases hf : e.frame with
    | none => simp [hf] at h
    | some fr =>
      cases ho : fr.pattern.source with
      | none => simp [hf,ho] at h
      | some src =>
        have parts : fr.callee = .strftime ∧ fr.pattern.value.text?.isSome = true ∧ src.external = true := by simpa [hf,ho] using h
        exact ⟨⟨fr.callee,0,fr.pattern,src⟩,
          ⟨trivial,fr.callee,[fr.pattern,fr.date],(),e.returned,⟨⟨fr,hf,rfl,rfl,rfl⟩,trivial,rfl⟩,
            rfl,⟨parts.1,rfl⟩,rfl,parts.2.1,ho⟩,parts.2.2⟩

instance (e : Observation) : Decidable e.violation := decidable_of_iff _ e.characterization.symm

end CWE.FormatOperand.Calendar
