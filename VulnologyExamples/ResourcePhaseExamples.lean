import Vulnology.Mod.ResourceLifetime
import Vulnology.CWE.ResourcePhaseControl
import Vulnology.CWE.CWE826PrematureRelease
import Vulnology.CWE.ResourcePhaseInvalidation

namespace CWE.ResourcePhaseExamples

inductive Phase where
  | building | serving
  deriving DecidableEq

inductive Op where
  | configure | read
  deriving DecidableEq

def service (generation : Nat) (executed : Option Op) : ResourcePhasePolicy Nat Phase Op Phase where
  inScope r _ := r = 7
  performed r _ op := r = generation ∧ executed = some op
  phaseAt _ t := t
  permits _ op phase := match op with
    | .configure => phase = .building
    | .read => phase = .serving

theorem configure_while_serving : OperationInWrongPhase (service 7 (some .configure)) 7 .serving :=
  ⟨rfl, .configure, ⟨rfl, rfl⟩, (by decide : Phase.serving ≠ Phase.building)⟩

theorem read_while_serving : ¬ OperationInWrongPhase (service 7 (some .read)) 7 .serving := by
  rintro ⟨_, _, ⟨_, eq⟩, forbidden⟩
  cases eq
  exact forbidden rfl

theorem no_operation (phase : Phase) : ¬ OperationInWrongPhase (service 7 none) 7 phase := by
  rintro ⟨_, _, ⟨_, impossible⟩, _⟩
  cases impossible

theorem different_generation (phase : Phase) : ¬ OperationInWrongPhase (service 8 (some .configure)) 7 phase :=
  fun ⟨_, _, ⟨same, _⟩, _⟩ => (by decide : (7 : Nat) ≠ 8) same

def publish (before : Phase) (_ : Unit) (after : Phase) : Prop := before = .building ∧ after = .serving

theorem configure_after_publication :
    ImproperResourceControl ((service 7 (some .configure)).protocol publish) .building := by
  apply (ResourcePhasePolicy.resourceControl_iff_reachable_wrongPhase _ _ _).mpr
  exact ⟨[()], .serving, .cons ⟨rfl, rfl⟩ (.nil _), 7, configure_while_serving⟩

open ResourceExamples (Record history)

inductive Actor where
  | product | reader
  deriving DecidableEq

def closeLog (completed : Bool) : List Record := [.openHandle 7, .closeHandle 7 completed true]

/-- The intention belongs to a particular generation, moment and actor. -/
def outstanding {n : Nat} (generation occurrence : Nat) (owner : Actor)
    (resource : Nat) (moment : Fin n) (actor : Actor) : Prop :=
  resource = generation ∧ moment.val = occurrence ∧ actor = owner

theorem release_while_needed (owner : Actor) :
    PrematureResourceRelease (history (closeLog true)) (outstanding 7 1 owner) 7 ⟨1, by decide⟩ :=
  ⟨trivial, rfl, owner, rfl, rfl, rfl⟩

theorem failed_close (owner : Actor) :
    ¬ PrematureResourceRelease (history (closeLog false)) (outstanding 7 1 owner) 7 ⟨1, by decide⟩ := by
  rintro ⟨_, released, _⟩
  cases released

theorem other_generation_intent (owner : Actor) :
    ¬ PrematureResourceRelease (history (closeLog true)) (outstanding 8 1 owner) 7 ⟨1, by decide⟩ :=
  fun ⟨_, _, _, same, _, _⟩ => (by decide : (7 : Nat) ≠ 8) same

theorem ended_intent (owner : Actor) :
    ¬ PrematureResourceRelease (history (closeLog true)) (outstanding 7 0 owner) 7 ⟨1, by decide⟩ :=
  fun ⟨_, _, _, _, same, _⟩ => (by decide : (1 : Nat) ≠ 0) same

theorem premature_close_without_later_operation :
    PrematureResourceRelease (history (closeLog true)) (outstanding 7 1 .reader) 7 ⟨1, by decide⟩ ∧
      ¬ ∃ t, OperationAfterRelease (history (closeLog true)) 7 t := by
  refine ⟨release_while_needed _, ?_⟩
  rintro ⟨t, _, _, prior, before, invalidated⟩
  have ordered : prior.val < t.val := before
  have bound : t.val < 2 := t.isLt
  have zero : prior = ⟨0, by decide⟩ := Fin.ext (show prior.val = 0 by omega)
  subst prior
  rcases invalidated with invalid | invalid | invalid <;> cases invalid

theorem stale_operation_without_premature_close :
    OperationInWrongPhase (history ResourceExamples.revoked).operationPhase 0 ⟨2, by decide⟩ ∧
      ¬ PrematureResourceRelease (history ResourceExamples.revoked)
        (outstanding 0 2 .reader) 0 ⟨2, by decide⟩ := by
  refine ⟨(operationAfterRelease_iff_wrongInvalidationPhase ..).mp ResourceExamples.revocation_without_free, ?_⟩
  rintro ⟨_, released, _⟩
  cases released

end CWE.ResourcePhaseExamples
