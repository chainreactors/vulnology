import Vulnology.CWE.TrngExhaustion

namespace VulnologyTests.Proofs.TrngExhaustion

theorem case_333_partial_value : (
open CWE CWE.TRNGExhaustion in partialValue.finding ∧ InsufficientEntropy partialValue.model.scheme () partialValue.model.entropy
) :=
CWE.TRNGExhaustion.partial_shortfall

theorem case_333_fallback_without_shortfall : (
open CWE CWE.TRNGExhaustion in fallbackValue.finding ∧ ¬ InsufficientEntropy fallbackValue.model.scheme () fallbackValue.model.entropy
) :=
CWE.TRNGExhaustion.fallback_without_shortfall

theorem case_333_other_source : (
open CWE CWE.TRNGExhaustion in ImproperExceptionalConditionHandling otherSource.model.handling () ∧ ¬ otherSource.finding
) :=
CWE.TRNGExhaustion.other_source

theorem case_333_refused : (
open CWE CWE.TRNGExhaustion in ¬ (⟨true,true,none⟩ : Sample).finding
) :=
by decide

theorem case_333_ordinary_draw : (
open CWE CWE.TRNGExhaustion in ¬ (⟨true,false,some 128⟩ : Sample).finding
) :=
by decide

theorem case_333_to_755 : (
open CWE CWE.TRNGExhaustion in ∀ {S L R T Q : Type} {m : Model S L R T Q} {s : S}, ImproperTRNGEntropyHandling m s → ImproperExceptionalConditionHandling m.handling s
) :=
CWE.TRNGExhaustion.to_755

theorem case_333_to_331 : (
open CWE CWE.TRNGExhaustion in ∀ {S L R T Q : Type} {m : Model S L R T Q} {s : S}, ImproperTRNGEntropyHandling m s → (∀ c r, m.handling.responded s c r → ¬ m.handling.intended s c r → ∃ law, m.produces s r law ∧ m.entropy.shortfall law) → InsufficientEntropy m.scheme s m.entropy
) :=
CWE.TRNGExhaustion.to_331

end VulnologyTests.Proofs.TrngExhaustion
