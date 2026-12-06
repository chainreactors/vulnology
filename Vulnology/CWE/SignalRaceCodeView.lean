import Vulnology.Mod.SignalRaceRuntime
import Vulnology.CWE.CWE479SignalNonReentrantCall
import Vulnology.CWE.CWE828SignalAsyncUnsafe
import Vulnology.CWE.CWE831MultipleSignalHandler

/-! Optional alignment of the same finite product's static code and dynamic
signal semantics. Associations alone provide no delivery feasibility, and a
non-reentrant body call alone provides no incompatible timing witness. -/
namespace CWE.SignalRaceRuntime

inductive Function where | metadataManager deriving DecidableEq

def SequenceOccurrence (config : Config) (moves : List (TransitionSystem.History.Move Machine Event))
    (handler : Handler) (invocation : Nat) (operation : Operation) : Prop :=
  ∃ earlier between later before delivery entered active action after signal interrupted,
    moves = earlier ++ [⟨before, delivery, entered⟩] ++ between ++ [⟨active, action, after⟩] ++ later ∧
    (execution config).delivers before delivery entered handler signal invocation interrupted ∧
    (execution config).executing active handler invocation ∧ performed config active after handler invocation operation

def canRepeatSequence (config : Config) (handler : Handler) (operation : Operation) : Prop :=
  ∃ moves final first second,
    TransitionSystem.History.Valid (Step config) (initial config) moves final ∧ first ≠ second ∧
    SequenceOccurrence config moves handler first operation ∧ SequenceOccurrence config moves handler second operation

abbrev codeView (config : Config) : SignalHandlerCode Handler Signal Operation Function where
  inScope := fun _ => True
  defined := fun _ => True
  contains := fun handler operation => operation ∈ config.code handler
  calls := fun operation function => function = .metadataManager ∧
    (operation = .beginShared .primary ∨ operation = .beginShared .secondary)
  nonReentrantFunction := fun function => function = .metadataManager
  nonReentrantSequence := fun _ => False
  interruptionUnsafe := fun operation =>
    match operation with | .observe _ => True | _ => False
  requiresAtMostOnce := fun handler operation =>
    (config.entryPolicy handler ≠ .unrestricted ∧ operation ∈ config.code handler) ∨
    match operation with | .onceEffect resource => config.onceEffect handler = some resource | _ => False
  canRepeat := canRepeatSequence config
  associated := fun handler signal => config.association signal = some handler

end CWE.SignalRaceRuntime
