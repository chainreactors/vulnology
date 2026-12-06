import Vulnology.CWE.EffectiveChoice

namespace CWE.FileUpload

/-- Fix the uploader, environment, contents and deployment in the context and file.
A choice is a reachable name or extension for those same contents. Handling
includes assigning a downstream behavior, even when its execution is deferred. -/
structure Naming (Context File Name Action : Type) where
  externallyUploaded : Context → File → Prop
  reachable : Context → File → Name → Prop
  handling : Context → File → Name → Option Action

/-- Type belongs to the actual file. The intake and the automatic consumer
belong to the same deployment and the danger judgment to that same environment. -/
structure Intake (Run Environment File Kind : Type) where
  kind : File → Kind
  admits : Run → Environment → File → Prop
  dangerous : Environment → Kind → Prop
  automatic : Run → Environment → File → Prop

end CWE.FileUpload

namespace CWE

def RelianceOnFileNameOrExtension (m : FileUpload.Naming C F N A) (c : C) (f : F) (a b : N) :=
  m.externallyUploaded c f ∧ EffectiveChoice.Changes (m.reachable c f) (m.handling c f) a b

def UnrestrictedUploadOfFileWithDangerousType (m : FileUpload.Intake R E F K) (r : R) (e : E) (f : F) :=
  m.admits r e f ∧ m.dangerous e (m.kind f) ∧ m.automatic r e f

namespace FileUpload

/-- Two reviewed names for the same contents. Each slot denotes a different name
only when the source binding has checked their identities and fixed the context. -/
structure Pair where
  uploaded : Bool
  canVary : Bool
  first : Option String
  second : Option String

def Pair.model (p : Pair) : Naming Unit Unit Bool String where
  externallyUploaded _ _ := p.uploaded = true
  reachable _ _ _ := p.canVary = true
  handling _ _ right := if right then p.second else p.first

def Pair.relies (p : Pair) := RelianceOnFileNameOrExtension p.model () () false true

theorem Pair.relies_iff (p : Pair) : p.relies ↔ p.uploaded = true ∧ p.canVary = true ∧
    (p.first.isSome && p.second.isSome && p.first != p.second) = true := by
  cases p with
  | mk uploaded canVary first second =>
    cases first <;> cases second <;> simp [relies,RelianceOnFileNameOrExtension,EffectiveChoice.Changes,model]

instance (p : Pair) : Decidable p.relies := decidable_of_iff _ p.relies_iff.symm

/-- The optional classification records an independently established judgment about
this file type in this environment. An unclassified file ranges over both judgments. -/
structure Assessment where
  admitted : Bool
  automaticallyProcessed : Bool
  dangerous : Option Bool

def Assessment.model (a : Assessment) (risk : Bool) : Intake Unit Unit Unit Unit where
  kind := id
  admits _ _ _ := a.admitted = true
  dangerous _ _ := risk = true
  automatic _ _ _ := a.automaticallyProcessed = true

def Assessment.possible (a : Assessment) := ∃ risk : Bool,
  (a.dangerous = none ∨ a.dangerous = some risk) ∧ UnrestrictedUploadOfFileWithDangerousType (a.model risk) () () ()

theorem Assessment.possible_iff (a : Assessment) : a.possible ↔
    a.admitted = true ∧ a.automaticallyProcessed = true ∧ a.dangerous ≠ some false := by
  cases a with
  | mk accept auto risk =>
    cases risk with
    | none => simp [possible,UnrestrictedUploadOfFileWithDangerousType,model,and_comm]
    | some value => cases value <;> simp [possible,UnrestrictedUploadOfFileWithDangerousType,model,and_comm]

instance (a : Assessment) : Decidable a.possible := decidable_of_iff _ a.possible_iff.symm

end FileUpload
end CWE
