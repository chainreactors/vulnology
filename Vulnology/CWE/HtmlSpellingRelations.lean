import Vulnology.CWE.HtmlSpellingCaption
import Vulnology.CWE.InteractionWeaknesses
import Vulnology.CWE.CWE675SingleOperation
import Vulnology.Mod.InputListProtection

namespace CWE.HTMLSpelling

/-- View 1000's second parent of CWE-86 needs two entities interpreting the
same generated page differently and an incorrect action due to that belief. -/
theorem to_436 {I W M U O E B S : Type} {g : Rendering I W M U O} {i}
    (h : ImproperWebIdentifierCharacterNeutralization g i) (system : InterpretingInteraction I E B W S)
    (scope : system.inScope i) (left right : E) (distinct : left ≠ right) (integrated : system.integrates i left right)
    (states : ∀ w r m o, g.page.elements.flow.produced i w → g.controlsThrough i w r m o →
      (g.token o).matches .internalInvalid = true →
      ∃ perceived actual, system.interprets i left w perceived ∧ system.interprets i right w actual ∧ perceived ≠ actual)
    (action : ∀ w perceived actual, system.interprets i left w perceived → system.interprets i right w actual →
      perceived ≠ actual → ∃ b, system.produces i left right b ∧ system.actsOnPerception i left right w perceived actual b ∧
        ¬ system.correct i left right b) : InterpretationConflict system i := by
  obtain ⟨_,_,_,_,w,_,change,_,r,m,_,_,_,_,_,site,control,shape⟩ := h
  obtain ⟨perceived,actual,l,r,disagree⟩ := states w r m site change.1 control shape
  obtain ⟨b,produced,acted,incorrect⟩ := action w perceived actual l r disagree
  exact ⟨scope,left,right,w,perceived,actual,b,distinct,integrated,l,r,disagree,produced,acted,incorrect⟩

theorem safe_integration {E B S : Type} (system : InterpretingInteraction Unit E B String S)
    (safe : ∀ l r b, system.integrates () l r → system.produces () l r b → system.correct () l r b) :
    ImproperWebIdentifierCharacterNeutralization (changed internalToken).model () ∧ ¬ InterpretationConflict system () :=
  ⟨by decide,correct_integrations_exclude_436 safe⟩

/-- PeerOf CWE-675 additionally requires distinct invocations of one operation.
Two adjacent input units do not by themselves supply an invocation history. -/
theorem once_only_boundary {R Op T : Type} (c : OperationContext R Op T) (r : R) (op : Op) (initial : T)
    (single : ∀ other, c.performs r op other → other = initial) :
    ImproperDoubledCharacterScriptNeutralization (changed doubledToken).model () ∧
      ¬ MultipleOperationsInSingleOperationContext c r op initial := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,other,distinct,ran⟩
  exact distinct (single other ran)

/-- PeerOf CWE-184 requires a relied-upon denylist that actually omitted the
independently unsafe input. A different validation mechanism is possible. -/
theorem allowlist_boundary {K : Type} (p : InputListProtection Unit K) (allow : p.mode = .allow) :
    ImproperWebIdentifierCharacterNeutralization (changed internalToken).model () ∧ ¬ IncompleteDenylist p () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,deny,_,_⟩
  simp [allow] at deny

def twoOperations : OperationContext Unit Unit Bool := ⟨fun _ _ => True,fun _ _ _ => True⟩

theorem repeated_operation : MultipleOperationsInSingleOperationContext twoOperations () () false :=
  ⟨trivial,trivial,true,by decide,trivial⟩

def omitted : InputListProtection Unit Nat where
  validation := ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true⟩,fun _ => False⟩
  project _ := 2
  entries := [1]
  mode := .deny
  reliesOnList _ := True

theorem omitted_entry : IncompleteDenylist omitted () :=
  ⟨⟨⟨trivial,trivial,trivial⟩,trivial⟩,rfl,by decide,fun h => h⟩

end CWE.HTMLSpelling
