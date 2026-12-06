import Vulnology.CWE.HtmlSpellingRelations

namespace VulnologyTests.Proofs.HtmlSpellingRelations

theorem html_spelling_independent_once : (
open CWE CWE.HTMLSpelling in ∀ {R Op T : Type} (c : OperationContext R Op T) (r : R) (op : Op) (initial : T), (∀ other, c.performs r op other → other = initial) → ImproperDoubledCharacterScriptNeutralization (changed doubledToken).model () ∧ ¬ MultipleOperationsInSingleOperationContext c r op initial
) :=
CWE.HTMLSpelling.once_only_boundary

theorem html_spelling_allowlist_only : (
open CWE CWE.HTMLSpelling in ∀ {K : Type} (p : InputListProtection Unit K), p.mode = .allow → ImproperWebIdentifierCharacterNeutralization (changed internalToken).model () ∧ ¬ IncompleteDenylist p ()
) :=
CWE.HTMLSpelling.allowlist_boundary

theorem html_spelling_85_overlap : (
open CWE CWE.HTMLSpelling in ImproperDoubledCharacterScriptNeutralization (changed doubledToken).model () ∧ MultipleOperationsInSingleOperationContext twoOperations () () false
) :=
⟨by decide,CWE.HTMLSpelling.repeated_operation⟩

theorem html_spelling_85_peer_only : (
open CWE CWE.HTMLSpelling in let a := {changed doubledToken with controlsThroughToken := false}; ¬ ImproperDoubledCharacterScriptNeutralization a.model () ∧ MultipleOperationsInSingleOperationContext twoOperations () () false
) :=
⟨by decide,CWE.HTMLSpelling.repeated_operation⟩

theorem html_spelling_86_overlap : (
open CWE CWE.HTMLSpelling in ImproperWebIdentifierCharacterNeutralization (changed internalToken).model () ∧ IncompleteDenylist omitted ()
) :=
⟨by decide,CWE.HTMLSpelling.omitted_entry⟩

theorem html_spelling_86_peer_only : (
open CWE CWE.HTMLSpelling in let a := {changed internalToken with controlsThroughToken := false}; ¬ ImproperWebIdentifierCharacterNeutralization a.model () ∧ IncompleteDenylist omitted ()
) :=
⟨by decide,CWE.HTMLSpelling.omitted_entry⟩

theorem html_spelling_86_to_436 : (
open CWE CWE.HTMLSpelling in ∀ {I W M U O E B S : Type} {g : Rendering I W M U O} {i}, ImproperWebIdentifierCharacterNeutralization g i → ∀ m : InterpretingInteraction I E B W S, m.inScope i → ∀ left right : E, left ≠ right → m.integrates i left right → (∀ w r b o, g.page.elements.flow.produced i w → g.controlsThrough i w r b o → (g.token o).matches .internalInvalid = true → ∃ p a, m.interprets i left w p ∧ m.interprets i right w a ∧ p ≠ a) → (∀ w p a, m.interprets i left w p → m.interprets i right w a → p ≠ a → ∃ b, m.produces i left right b ∧ m.actsOnPerception i left right w p a b ∧ ¬ m.correct i left right b) → InterpretationConflict m i
) :=
CWE.HTMLSpelling.to_436

theorem html_spelling_86_correct_system : (
open CWE CWE.HTMLSpelling in ∀ {E B S : Type} (m : InterpretingInteraction Unit E B String S), (∀ l r b, m.integrates () l r → m.produces () l r b → m.correct () l r b) → ImproperWebIdentifierCharacterNeutralization (changed internalToken).model () ∧ ¬ InterpretationConflict m ()
) :=
CWE.HTMLSpelling.safe_integration

end VulnologyTests.Proofs.HtmlSpellingRelations
