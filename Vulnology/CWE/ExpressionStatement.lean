import Vulnology.CWE.DirectiveGrammar

namespace CWE.DirectiveGrammar

variable {I W M S : Type}

theorem to_74 {g : Grammar I W M S} {i} (h : ExpressionLanguageInjection g i) : DownstreamInjection g.elements i :=
  injectionInContext_implies_downstreamInjection h

theorem to_77 {g : Grammar I W M S} {c : CommandFlow I W M} {i} (h : ExpressionLanguageInjection g i)
    (same : c.elements = g.elements)
    (reader : ∀ w o, g.context .expression i w o → c.interpretCommand (c.language i) w o) :
    CommandInjection c i := by
  unfold CommandInjection
  rw [same]
  exact in_context h reader

theorem other_downstream : let a := {changed with expression := false}
    DownstreamInjection a.grammar.elements () ∧ ¬ ExpressionLanguageInjection a.grammar () := by
  let a := {changed with expression := false}
  exact ⟨injectionInContext_implies_downstreamInjection (by decide : TemplateEngineInjection a.grammar ()),by decide⟩

theorem no_command_reader (c : CommandFlow Unit Unit LiteralDelivery.Frame)
    (absent : ∀ w o, ¬ c.interpretCommand (c.language ()) w o) :
    ExpressionLanguageInjection changed.grammar () ∧ ¬ CommandInjection c () := by
  refine ⟨peer_overlap.1,?_⟩
  rintro ⟨_,_,_,_,w,o,_,read⟩
  exact absent w o read

/-- A later pass can be attributed only if it actually reads the first pass's
result as its input and has its own control-changing statement witness. -/
def Reprocessed {W₂ M₂ S₂ : Type} (first : Grammar I W M S) (second : Grammar M W₂ M₂ S₂) (i : I)
    (delivered : I → W → M → Prop) : Prop :=
  ∃ w value, first.elements.flow.produced i w ∧ first.elements.flow.interpret w (some value) ∧
    delivered i w value ∧ ExpressionLanguageInjection second value

theorem later_pass {W₂ M₂ S₂ : Type} {first : Grammar I W M S} {second : Grammar M W₂ M₂ S₂} {i w value}
    {delivered : I → W → M → Prop} (produced : first.elements.flow.produced i w)
    (actual : first.elements.flow.interpret w (some value)) (sent : delivered i w value)
    (later : ExpressionLanguageInjection second value) : Reprocessed first second i delivered :=
  ⟨w,value,produced,actual,sent,later⟩

theorem no_later_pass {W₂ M₂ S₂ : Type} (first : Grammar I W M S) (second : Grammar M W₂ M₂ S₂) (i : I)
    (delivered : I → W → M → Prop) (absent : ∀ w v, ¬ delivered i w v) :
    ¬ Reprocessed first second i delivered := by
  rintro ⟨w,v,_,_,sent,_⟩
  exact absent w v sent

end CWE.DirectiveGrammar
