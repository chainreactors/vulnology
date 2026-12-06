import Vulnology.CWE.StartupObservation
import Vulnology.CWE.RecoveryMenu
import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.CWE.ResourceInitializationModel
import Vulnology.Mod.ExceptionalHandling
import Vulnology.CWE.SecureDesignPrinciples

namespace CWE.StartupRecoveryExamples

def unchanged := StartupFailure.observed true true (.continued ([] : List Unit))

theorem nonexit : NonExitOnFailedInitialization unchanged () :=
  (StartupFailure.observed_iff _ _ _).mpr ⟨rfl, rfl, rfl⟩

def options (allowed : List Bool) : RecoveryMenu Bool :=
  ⟨true, [false, true], allowed, fun a b => a || !b⟩

theorem secure_choice_permitted :
    NonExitOnFailedInitialization unchanged () ∧ ¬ NotFailingSecurely (options [false, true]).model () :=
  ⟨nonexit, fun h => by have := (RecoveryMenu.correct _).mpr h; contradiction⟩

theorem repaired_then_continued :
    ¬ NonExitOnFailedInitialization (StartupFailure.observed true true (.continued [()])) () := by
  rw [StartupFailure.observed_iff]
  simp

def sameDestination : ControlResume.Observation Unit Unit Unit :=
  ⟨(), .detected (), some (), (· = some ())⟩

theorem valid_location_after_ignored_error :
    NonExitOnFailedInitialization unchanged () ∧ ¬ IncorrectControlFlowScoping sameDestination.model () :=
  ⟨nonexit, fun h => (ControlResume.Observation.incorrect_iff _).mp h rfl⟩

theorem satisfied_resource_contract {i : ResourceInitialization R T} {r t}
    (satisfied : ¬ i.violatesContract r t) :
    NonExitOnFailedInitialization unchanged () ∧ ¬ ImproperInitialization i r t :=
  ⟨nonexit, completeInitializationContract_excludes_improperInitialization satisfied⟩

theorem weak_design : NotFailingSecurely (options [false]).model () :=
  (RecoveryMenu.correct _).mp rfl

def protectedResponse : ExceptionalConditionHandling Unit Unit Bool where
  toExceptionalConditions := ExceptionalConditions.observed true true
  responded _ _ response := response = some true
  intended _ _ response := response = some true

theorem implementation_overrides_weak_design :
    NotFailingSecurely (options [false]).model () ∧ ¬ ImproperExceptionalConditionHandling protectedResponse () :=
  ⟨weak_design, correctResponses_exclude_exceptionalHandlingFailure (fun _ _ _ reached => reached)⟩

theorem unselected_principle {assessment : Conventions.Assessment A S E} {established}
    (absent : ∀ rule ∈ assessment.approved, ¬ established rule) :
    NotFailingSecurely (options [false]).model () ∧ ¬ ViolationOfSecureDesignPrinciples assessment established :=
  ⟨weak_design, SecureDesign.unestablished_rules _ _ absent⟩

end CWE.StartupRecoveryExamples
