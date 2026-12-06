namespace CWE

/-- A decision has a speaker, a subject action (including its request context)
and a position in this execution. A denial is a completed consultation. -/
structure UserDecision (Actor Action : Type) where
  speaker : Actor
  subject : Action
  atStep : Nat
  allowed : Bool
  deriving DecidableEq

structure HumanAuthorization (Actor Action : Type) where
  owner : Actor
  proxies : List Actor
  operation : Action
  securityCritical : Bool
  requiresHuman : Bool
  proceededAt : Option Nat
  decisions : List (UserDecision Actor Action)

def HumanAuthorization.prior [DecidableEq U] [DecidableEq A] (e : HumanAuthorization U A) (step : Nat) : Bool :=
  e.decisions.any fun d =>
    (d.speaker == e.owner || e.proxies.contains d.speaker) && d.subject == e.operation && d.atStep < step

def MissingUserInteraction [DecidableEq U] [DecidableEq A] (e : HumanAuthorization U A) : Prop :=
  e.securityCritical = true ∧ e.requiresHuman = true ∧
    match e.proceededAt with
    | none => False
    | some step => e.prior step = false

instance [DecidableEq U] [DecidableEq A] (e : HumanAuthorization U A) : Decidable (MissingUserInteraction e) := by
  unfold MissingUserInteraction
  cases e.proceededAt <;> infer_instance

theorem consultation_boundaries :
    let e : HumanAuthorization Nat Nat := ⟨1, [2], 7, true, true, some 4, []⟩
    MissingUserInteraction e ∧
    ¬ MissingUserInteraction { e with decisions := [⟨2, 7, 3, true⟩] } ∧
    ¬ MissingUserInteraction { e with proceededAt := none, decisions := [⟨1, 7, 3, false⟩] } ∧
    ¬ MissingUserInteraction { e with decisions := [⟨1, 7, 3, false⟩] } ∧
    MissingUserInteraction { e with decisions := [⟨1, 7, 4, true⟩, ⟨2, 8, 1, true⟩, ⟨3, 7, 1, true⟩] } ∧
    ¬ MissingUserInteraction { e with requiresHuman := false } ∧
    ¬ MissingUserInteraction { e with securityCritical := false } := by decide

/-- A presentation can encode any reviewed modality and setting, including
visual contrast, timing, placement or an accessible announcement. -/
structure OperationWarning (Presentation : Type) where
  dangerousOrSensitive : Bool
  presented : Option Presentation
  warrantsAttention : Presentation → Bool

def InsufficientUIWarning (e : OperationWarning P) : Prop :=
  e.dangerousOrSensitive = true ∧
    match e.presented with
    | none => False
    | some presentation => e.warrantsAttention presentation = false

instance (e : OperationWarning P) : Decidable (InsufficientUIWarning e) := by
  unfold InsufficientUIWarning
  cases e.presented <;> infer_instance

theorem warning_boundaries :
    let e : OperationWarning Bool := ⟨true, some false, id⟩
    InsufficientUIWarning e ∧ ¬ InsufficientUIWarning { e with presented := some true } ∧
    ¬ InsufficientUIWarning { e with presented := none } ∧
    ¬ InsufficientUIWarning { e with dangerousOrSensitive := false } := by decide

end CWE
