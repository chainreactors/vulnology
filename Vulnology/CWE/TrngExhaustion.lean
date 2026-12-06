import Vulnology.CWE.RandomScheme
import Vulnology.Mod.ExceptionalHandling

namespace CWE.TRNGExhaustion

/-- The single handled condition is entropy exhaustion of the site's true
random generator. `produces` links a response to the law of the value it hands
out, and every such law is the one the site applies. -/
structure Model (Site Law Reading Limit Response : Type) where
  trng : Site → Prop
  handling : ExceptionalConditionHandling Site Unit Response
  scheme : RandomScheme Site Law
  entropy : EntropyRule Law Reading Limit
  produces : Site → Option Response → Law → Prop
  linked : ∀ s r law, produces s r law → scheme.applied s law

variable {S L R T Q : Type}

abbrev _root_.CWE.ImproperTRNGEntropyHandling (m : Model S L R T Q) (s : S) : Prop :=
  m.trng s ∧ ImproperExceptionalConditionHandling m.handling s

theorem to_755 {m : Model S L R T Q} {s : S} (h : ImproperTRNGEntropyHandling m s) :
    ImproperExceptionalConditionHandling m.handling s := h.2

theorem to_331 {m : Model S L R T Q} {s : S} (h : ImproperTRNGEntropyHandling m s)
    (issues : ∀ c r, m.handling.responded s c r → ¬ m.handling.intended s c r →
      ∃ law, m.produces s r law ∧ m.entropy.shortfall law) : InsufficientEntropy m.scheme s m.entropy := by
  obtain ⟨_,_,_,c,r,_,_,responded,improper⟩ := h
  obtain ⟨law,made,short⟩ := issues c r responded improper
  exact ⟨law,m.linked s r law made,short⟩

/-- `issued` is the entropy, in bits, of the value handed out after the draw;
`none` is a refusal. The contract under exhaustion is refusal. -/
structure Sample where
  trng : Bool
  exhausted : Bool
  issued : Option Nat

def Sample.model (s : Sample) : Model Unit Nat Nat Nat Nat where
  trng _ := s.trng = true
  handling := {
    inScope := fun _ => True, reached := fun _ => True, unusual := fun _ _ => True,
    holds := fun _ _ => s.exhausted = true, responded := fun _ _ r => r = s.issued, intended := fun _ _ r => r = none }
  scheme := ⟨fun _ law => s.issued = some law⟩
  entropy := ⟨some,(· < ·),128⟩
  produces _ r law := r = some law ∧ s.issued = some law
  linked _ _ _ h := h.2

abbrev Sample.finding (s : Sample) := ImproperTRNGEntropyHandling s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔ s.trng = true ∧ s.exhausted = true ∧ s.issued ≠ none := by
  obtain ⟨trng,exhausted,issued⟩ := s
  cases trng <;> cases exhausted <;> cases issued <;>
    simp [Sample.finding,ImproperTRNGEntropyHandling,ImproperExceptionalConditionHandling,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def partialValue : Sample := ⟨true,true,some 64⟩

def fallbackValue : Sample := ⟨true,true,some 128⟩

def otherSource : Sample := ⟨false,true,some 64⟩

theorem partial_shortfall : partialValue.finding ∧ InsufficientEntropy partialValue.model.scheme () partialValue.model.entropy :=
  ⟨by decide,⟨64,rfl,64,rfl,show (64 : Nat) < 128 by decide⟩⟩

theorem fallback_without_shortfall :
    fallbackValue.finding ∧ ¬ InsufficientEntropy fallbackValue.model.scheme () fallbackValue.model.entropy := by
  refine ⟨by decide,?_⟩
  rintro ⟨law,applied,x,measured,below⟩
  cases Option.some.inj applied
  cases Option.some.inj measured
  exact absurd (show (128 : Nat) < 128 from below) (by decide)

theorem other_source : ImproperExceptionalConditionHandling otherSource.model.handling () ∧ ¬ otherSource.finding :=
  ⟨⟨trivial,trivial,(),some 64,trivial,rfl,rfl,fun h => Option.noConfusion h⟩,by decide⟩

end CWE.TRNGExhaustion
