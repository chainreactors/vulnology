namespace CWE.TechnicalDocumentation

inductive Area where
  | elements | design | io | execution | errors
  deriving DecidableEq, BEq

structure Requirement where
  area : Area
  topic : String
  acceptable : List String

structure Standard where
  scope : String
  required : List Requirement

abbrev Descriptions := List (String × String)

structure Corpus where
  scope : String
  /-- `none` means the design inventory was not established. -/
  designPresent : Option Bool
  /-- `some []` is an inspected area without descriptions; `none` is unknown. -/
  descriptions : Area → Option Descriptions

def Requirement.missing (rule : Requirement) (corpus : Corpus) : Prop :=
  ∃ descriptions ∈ corpus.descriptions rule.area,
    !(descriptions.any fun (topic, text) => topic == rule.topic && text ∈ rule.acceptable) = true

instance (rule : Requirement) (corpus : Corpus) : Decidable (rule.missing corpus) := by
  unfold Requirement.missing
  infer_instance

def Standard.hasGap (standard : Standard) (corpus : Corpus) (select : Area → Bool) : Prop :=
  standard.scope = corpus.scope ∧ ∃ rule ∈ standard.required, select rule.area = true ∧ rule.missing corpus

instance (standard : Standard) (corpus : Corpus) (select : Area → Bool) :
    Decidable (standard.hasGap corpus select) := by
  unfold Standard.hasGap
  infer_instance

theorem Standard.hasGap_mono {standard : Standard} {corpus : Corpus} {select includeArea : Area → Bool}
    (included : ∀ area, select area = true → includeArea area = true)
    (gap : standard.hasGap corpus select) : standard.hasGap corpus includeArea := by
  obtain ⟨scope, rule, required, selected, missing⟩ := gap
  exact ⟨scope, rule, required, included rule.area selected, missing⟩

end CWE.TechnicalDocumentation

namespace CWE

open TechnicalDocumentation

def InsufficientTechnicalDocumentation (standard : Standard) (corpus : Corpus) : Prop :=
  standard.hasGap corpus (fun _ => true)

def MissingDocumentationForDesign (corpus : Corpus) : Prop := corpus.designPresent = some false

def IncompleteDesignDocumentation (standard : Standard) (corpus : Corpus) : Prop :=
  corpus.designPresent = some true ∧ standard.hasGap corpus (· == .design)

def IncompleteIODocumentation (standard : Standard) (corpus : Corpus) : Prop :=
  standard.hasGap corpus (· == .io)

def IncompleteDocumentationOfProgramExecution (standard : Standard) (corpus : Corpus) : Prop :=
  standard.hasGap corpus (· == .execution)

def InsufficientDocumentationOfErrorHandling (standard : Standard) (corpus : Corpus) : Prop :=
  standard.hasGap corpus (· == .errors)

instance (standard : Standard) (corpus : Corpus) : Decidable (InsufficientTechnicalDocumentation standard corpus) :=
  inferInstanceAs (Decidable (standard.hasGap corpus (fun _ => true)))

instance (corpus : Corpus) : Decidable (MissingDocumentationForDesign corpus) :=
  inferInstanceAs (Decidable (corpus.designPresent = some false))

instance (standard : Standard) (corpus : Corpus) : Decidable (IncompleteDesignDocumentation standard corpus) :=
  inferInstanceAs (Decidable (corpus.designPresent = some true ∧ standard.hasGap corpus (· == .design)))

instance (standard : Standard) (corpus : Corpus) : Decidable (IncompleteIODocumentation standard corpus) :=
  inferInstanceAs (Decidable (standard.hasGap corpus (· == .io)))

instance (standard : Standard) (corpus : Corpus) : Decidable (IncompleteDocumentationOfProgramExecution standard corpus) :=
  inferInstanceAs (Decidable (standard.hasGap corpus (· == .execution)))

instance (standard : Standard) (corpus : Corpus) : Decidable (InsufficientDocumentationOfErrorHandling standard corpus) :=
  inferInstanceAs (Decidable (standard.hasGap corpus (· == .errors)))

end CWE
