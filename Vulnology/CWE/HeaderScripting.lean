import Vulnology.CWE.CWE116OutputEncoding

namespace CWE.HeaderScripting

inductive Shape where | value | script
  deriving DecidableEq

/-- `rawReader` is a browser component that processes this response header as
raw text. The intended structure of a header value is plain data. -/
structure Model (I W M : Type) where
  encoding : OutputEncoding I W M Shape
  header : I → W → Prop
  rawReader : W → Prop

variable {I W M : Type}

def Violation (m : Model I W M) (i : I) : Prop :=
  m.encoding.flow.inScope i ∧ ∃ w o, m.encoding.flow.produced i w ∧ m.header i w ∧ m.rawReader w ∧
    m.encoding.flow.interpret w o ∧ m.encoding.structureOf o = some .script ∧ m.encoding.intendedStructure i = .value

abbrev _root_.CWE.ImproperHTTPHeaderScriptingNeutralization (m : Model I W M) (i : I) : Prop := Violation m i

theorem to_116 {m : Model I W M} {i : I} (h : Violation m i) : ImproperOutputEncoding m.encoding i := by
  obtain ⟨scope,w,o,made,_,_,read,script,intended⟩ := h
  exact ⟨scope,w,o,made,read,by rw [script,intended]; decide⟩

structure Sample where
  external : Bool
  header : Bool
  scripting : Bool
  rawReader : Bool

def Sample.model (s : Sample) : Model Unit Unit Shape where
  encoding := {
    flow := ⟨fun _ => s.external = true,fun _ _ => True,
      fun _ o => o = some (if s.scripting then .script else .value),fun _ _ => True⟩
    structureOf := id
    intendedStructure _ := .value }
  header _ _ := s.header = true
  rawReader _ := s.rawReader = true

theorem Sample.violation_iff (s : Sample) : Violation s.model () ↔
    s.external = true ∧ s.header = true ∧ s.rawReader = true ∧ s.scripting = true := by
  obtain ⟨external,header,scripting,raw⟩ := s
  cases external <;> cases header <;> cases scripting <;> cases raw <;> simp [Violation,Sample.model]

instance (s : Sample) : Decidable (Violation s.model ()) := decidable_of_iff _ s.violation_iff.symm

def body : Model Unit Unit Shape :=
  { (Sample.model ⟨true,false,true,true⟩) with header := fun _ _ => False }

theorem body_only : ImproperOutputEncoding body.encoding () ∧ ¬ Violation body () := by
  refine ⟨⟨rfl,(),some .script,trivial,rfl,by decide⟩,?_⟩
  rintro ⟨_,_,_,_,placed,_⟩
  exact placed

end CWE.HeaderScripting
