import Vulnology.CWE.DescriptorBindingTrace
import Vulnology.CWE.HandleReleaseParents
import Vulnology.Theories.CheckedAssessment

/-! The host identifies the last required use and the release deadline for
one binding. The selected use and acquisition must exist in this execution. -/
namespace CWE.DescriptorReleaseSource

open DescriptorRuntime ResourceTrace
open DescriptorLifetimeSource (Key Observation)

structure Contract where
  key : Key
  acquisition : Nat
  lastRequiredUse : Nat
  dueAt : Nat

inductive Error where
  | missingContract
  | trace (reason : DescriptorLifetimeSource.Error)
  | differentLifetime | invalidDeadline | unconfirmedUse (site : Nat)
  deriving DecidableEq

structure Evidence where
  observed : Observation
  contract : Contract

abbrev Evidence.handles (e : Evidence) : HandleManagement Nat (Fin e.observed.records.length) where
  release.history := { history e.observed.records with
    lifetimeEnded := fun fd t => fd = e.observed.descriptor ∧ t.val = e.contract.lastRequiredUse }
  release.releaseDue fd t := fd = e.observed.descriptor ∧ e.contract.dueAt ≤ t.val
  release.correctRelease fd t := (recordAt e.observed.records t).correctRelease fd = true
  opened fd t := recordAt e.observed.records t = .openHandle fd

abbrev Evidence.missing (e : Evidence) :=
  MissingHandleRelease e.handles e.observed.descriptor e.observed.moment

instance (e : Evidence) : Decidable e.missing := by
  dsimp [Evidence.missing, MissingHandleRelease, MissingResourceRelease, Evidence.handles,
    ResourceHistory.AtOrBefore, history]
  infer_instance

def inspectEvaluation (actual : Evaluation) (approved : Option Contract) (site : Nat) : Except Error Evidence := do
  let contract ← CheckedInput.require .missingContract approved
  if contract.dueAt < contract.lastRequiredUse then throw .invalidDeadline
  let observation ← (DescriptorLifetimeSource.inspectEvaluation actual contract.key site).mapError Error.trace
  if observation.descriptor != contract.acquisition then throw .differentLifetime
  if observation.records[contract.lastRequiredUse]? != some (.useHandle observation.descriptor) then
    throw (.unconfirmedUse contract.lastRequiredUse)
  let machine ← actual.state.mapError (Error.trace ∘ DescriptorLifetimeSource.Error.preparation)
  let frame ← CheckedInput.require (.unconfirmedUse contract.lastRequiredUse) machine.frames[contract.lastRequiredUse]?
  if frame.error.isSome then throw (.unconfirmedUse contract.lastRequiredUse)
  return ⟨observation, contract⟩

abbrev inspect (run : ActualRun) := inspectEvaluation run.result.1

def assess (run : ActualRun) (approved : Option Contract) (site : Nat) : Except Error Bool :=
  (inspect run approved site).map (fun e => decide e.missing)

theorem positive_iff (run approved site) : assess run approved site = .ok true ↔
    ∃ e, inspect run approved site = .ok e ∧ e.missing :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (run approved site) : assess run approved site = .ok false ↔
    ∃ e, inspect run approved site = .ok e ∧ ¬ e.missing :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (run approved site err) : assess run approved site = .error err ↔
    inspect run approved site = .error err := CheckedAssessment.error_iff _ _ _

end CWE.DescriptorReleaseSource
