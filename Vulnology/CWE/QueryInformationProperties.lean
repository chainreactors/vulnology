import Vulnology.CWE.QueryInformationModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.QueryInformationRuntime

namespace CWE.QueryInformationRuntime

/-- Positive information permission is independent of original resource access;
unknown evidence is never interpreted as a denial or a public fact. -/
theorem absent_policy_is_unknown (actor information) :
    authorization ⟨[],none,none,none,none,none,none,none,none⟩ actor information = none := by rfl

def Known (knowledge : Knowledge) : Prop :=
  knowledge.posterior ≠ [] ∧ ∀ candidate ∈ knowledge.posterior, candidate.2 = knowledge.fact
def Uncertain (knowledge : Knowledge) : Prop :=
  ∃ candidate ∈ knowledge.prior, candidate.2 ≠ knowledge.fact

theorem learned_requires_actual_prior_and_posterior (program environment state)
    (learned : SensitiveInformationThroughDataQueries (inferenceModel program environment state) ()) :
    ∃ knowledge, verifiedKnowledge program environment state knowledge ∧ Uncertain knowledge ∧ Known knowledge := by
  rcases learned with ⟨knowledge,information,_,⟨_,verified,same,_⟩,_,_,uncertain,known⟩
  subst information
  exact ⟨knowledge,verified,uncertain,known⟩

theorem uncertainty_requires_nonempty_prior (knowledge : Knowledge) (uncertain : Uncertain knowledge) :
    knowledge.prior ≠ [] := by
  rcases uncertain with ⟨candidate,present,_⟩
  intro empty
  rw [empty] at present
  exact List.not_mem_nil present

theorem unchanged_fact_uncertainty_excludes_202 (program environment state)
    (ambiguous : ∀ knowledge, verifiedKnowledge program environment state knowledge → ¬ Known knowledge) :
    ¬ SensitiveInformationThroughDataQueries (inferenceModel program environment state) () := by
  intro learned
  rcases learned_requires_actual_prior_and_posterior program environment state learned with ⟨knowledge,verified,_,known⟩
  exact ambiguous knowledge verified known

theorem no_inference_excludes_202 (program environment state) (empty : state.knowledge = []) :
    ¬ SensitiveInformationThroughDataQueries (inferenceModel program environment state) () := by
  rintro ⟨knowledge,_,_,⟨_,⟨present,_⟩,_⟩,_⟩
  rw [empty] at present
  exact List.not_mem_nil present

def observationsPublic (environment : Environment) (state : Machine) : Bool :=
  state.observations.all fun observed => observed.content.all fun information => sensitivity environment information == some false

theorem public_observations_exclude_sensitive_content (program environment state)
    (public : observationsPublic environment state = true) (observed information)
    (actual : (contentModel program environment state).SensitiveAt () observed information) : False := by
  rcases actual with ⟨_,⟨present,_⟩,contained,sensitive⟩
  have allowed : sensitivity environment information = some false := by
    simpa only [beq_iff_eq] using List.all_eq_true.mp (List.all_eq_true.mp public observed present) information contained
  change sensitivity environment information = some true at sensitive
  rw [allowed] at sensitive
  contradiction

theorem public_observations_exclude_612_1230 (program environment state)
    (public : observationsPublic environment state = true) :
    ¬ ImproperAuthorizationOfSensitiveIndex (indexModel program environment state) () ∧
    ¬ SensitiveInformationThroughMetadata (metadataModel program environment state) () := by
  constructor
  · rintro ⟨_,observed,information,_,actual,_⟩
    exact public_observations_exclude_sensitive_content program environment state public observed information actual
  · rintro ⟨_,observed,information,_,actual,_⟩
    exact public_observations_exclude_sensitive_content program environment state public observed information actual

theorem run_failed (program available requests state reason) (failed : state.failure = some reason) :
    run (evaluate program) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,evaluate_failed program available request state reason failed] using ih

/-- An explicitly aligned statistical inference can also expose derived metadata
when the same target's original document is protected. Taxonomy alone supplies no entailment. -/
abbrev inferredMetadataModel (program : Program) (environment : Environment) (state : Machine) : DerivedInformation Unit Nat Knowledge Nat Nat where
  content := (inferenceModel program environment state).content
  derivedFrom := fun _ document knowledge information => ∃ target,
    environment.target = some target ∧ target.document = document ∧
    targetFact target environment.world = .ok information ∧ knowledge.fact = information ∧ Known knowledge
  originalProtected := originalProtected environment
  available := fun _ knowledge actor information => knowledge.actor = actor ∧ knowledge.fact = information ∧ Known knowledge

end CWE.QueryInformationRuntime
