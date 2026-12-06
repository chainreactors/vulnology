import Vulnology.CWE.LiteralDelivery

namespace CWE.DirectiveGrammar

inductive Role where
  | expression | template
  deriving DecidableEq

/-- A grammar describes both control structure and the reader which actually
recognized a statement or directive on the selected input, wire and outcome. -/
structure Grammar (I W M Shape : Type) where
  elements : SpecialElementFlow I W M
  control : Option M → Shape
  intended : I → Shape
  reads : Role → I → W → Option M → Prop

def Grammar.context {I W M S : Type} (g : Grammar I W M S) (r : Role) (i : I) (w : W) (o : Option M) : Prop :=
  g.reads r i w o ∧ g.control o ≠ g.intended i

abbrev Failure {I W M S : Type} (g : Grammar I W M S) (r : Role) (i : I) :=
  InjectionInContext g.elements (g.context r) i

end CWE.DirectiveGrammar

namespace CWE

variable {I W M S : Type}

abbrev ExpressionLanguageInjection (g : DirectiveGrammar.Grammar I W M S) (i : I) := DirectiveGrammar.Failure g .expression i
abbrev TemplateEngineInjection (g : DirectiveGrammar.Grammar I W M S) (i : I) := DirectiveGrammar.Failure g .template i

namespace DirectiveGrammar

structure Assessment where
  external : Bool
  constructed : Bool
  special : Bool
  expression : Bool
  template : Bool
  intended : LiteralDelivery.Frame
  decoded : LiteralDelivery.Frame

def Assessment.reads (a : Assessment) : Role → Bool
  | .expression => a.expression
  | .template => a.template

def Assessment.grammar (a : Assessment) : Grammar Unit Unit LiteralDelivery.Frame (Option (List String)) where
  elements := {
    flow := ⟨fun _ => True,fun _ _ => a.constructed = true,fun _ o => o = some a.decoded,fun _ v => v = a.intended⟩
    received _ := True
    externallyInfluenced _ := a.external = true
    constructed _ := a.constructed = true
    special _ _ := a.special = true
    intended _ o := o = some a.intended }
  control := Option.map LiteralDelivery.Frame.control
  intended _ := some a.intended.control
  reads role _ _ _ := a.reads role = true

theorem Assessment.failure_iff (a : Assessment) (r : Role) :
    Failure a.grammar r () ↔ a.external = true ∧ a.constructed = true ∧ a.special = true ∧
      a.decoded ≠ a.intended ∧ a.reads r = true ∧ a.decoded.control ≠ a.intended.control := by
  simp [Failure,InjectionInContext,Grammar.context,SpecialElementChange,Assessment.grammar,and_assoc]

instance (a : Assessment) (r : Role) : Decidable (Failure a.grammar r ()) :=
  decidable_of_iff _ (a.failure_iff r).symm

/-- Only semantic control labels occur in these abstract witnesses. -/
def changed : Assessment := ⟨true,true,true,true,true,⟨["literal"],["A"]⟩,⟨["field"],["A"]⟩⟩

theorem peer_overlap : ExpressionLanguageInjection changed.grammar () ∧ TemplateEngineInjection changed.grammar () := by decide
theorem expression_only : let a := {changed with template := false}
    ExpressionLanguageInjection a.grammar () ∧ ¬ TemplateEngineInjection a.grammar () := by decide
theorem template_only : let a := {changed with expression := false}
    TemplateEngineInjection a.grammar () ∧ ¬ ExpressionLanguageInjection a.grammar () := by decide

/-- Project a recognized role to an independently supplied interpretation of
the same wire and result. The target cannot borrow another construction. -/
theorem in_context {g : Grammar I W M S} {r i} (h : Failure g r i)
    {context : I → W → Option M → Prop} (bind : ∀ w o, g.context r i w o → context i w o) :
    InjectionInContext g.elements context i := by
  rcases h with ⟨scope,received,external,built,w,o,changed,role⟩
  exact ⟨scope,received,external,built,w,o,changed,bind w o role⟩

end DirectiveGrammar
end CWE
