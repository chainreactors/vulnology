import Vulnology.Theories.Material
import Vulnology.CWE.NeutralizationModel
import Vulnology.CWE.XmlConstruction

namespace CWE.XMLQuery

inductive Language where | xpath | xquery
  deriving DecidableEq, BEq, Lean.FromJson

def Language.query : Language → QueryLanguage
  | .xpath => .other "XPath"
  | .xquery => .other "XQuery"

structure Model (I W M : Type) where
  query : QueryFlow I W M
  dynamicExpression : I → W → Prop
  readsXMLDatabase : I → W → Prop

variable {I W M : Type}

def Model.applies (m : Model I W M) (l : Language) (i : I) (w : W) (o : Option M) : Prop :=
  m.query.language i = l.query ∧ m.dynamicExpression i w ∧ m.readsXMLDatabase i w ∧
    m.query.accessesDataStore i w ∧ m.query.interpretQuery l.query w o

def Violation (l : Language) (m : Model I W M) (i : I) : Prop :=
  InjectionInContext m.query.elements (m.applies l) i

abbrev _root_.CWE.XPathInjection (m : Model I W M) (i : I) := Violation .xpath m i
abbrev _root_.CWE.XQueryInjection (m : Model I W M) (i : I) := Violation .xquery m i

theorem to_query {l} {m : Model I W M} {i} (bad : Violation l m i) : QueryInjection m.query i := by
  obtain ⟨a,b,c,d,w,o,change,lang,_,_,store,parsed⟩ := bad
  exact ⟨a,b,c,d,w,o,change,store,lang.symm ▸ parsed⟩

/-- The additional XML endpoint must expose a controlled facet of this same
  changed wire and interpretation. Reading XML alone does not establish it. -/
theorem to_xml {l} {m : Model I W M} {i} (bad : Violation l m i)
    (endpoint : XMLConstruction.Model I W M) (same : endpoint.elements = m.query.elements)
    (facet : ∀ w o, SpecialElementChange m.query.elements i w o →
      m.applies l i w o → endpoint.context i w o) : XMLInjection endpoint i := by
  obtain ⟨a,b,c,d,w,o,change,applied⟩ := bad
  unfold XMLInjection InjectionInContext
  rw [same]
  exact ⟨a,b,c,d,w,o,change,facet w o change applied⟩

structure Observation where
  language : Language
  external : Bool
  dynamicExpression : Bool
  readsXMLDatabase : Bool
  special : Bool
  intended : List String
  actual : List String

def Observation.model (v : Observation) : Model Unit Unit (List String) where
  query := {
    elements := {
      flow := ⟨fun _ => True,fun _ _ => True,fun _ o => o = some v.actual,fun _ x => x = v.intended⟩
      received _ := True
      externallyInfluenced _ := v.external = true
      constructed _ := True
      special _ _ := v.special = true
      intended _ o := o = some v.intended }
    accessesDataStore _ _ := True
    language _ := v.language.query
    interpretQuery language _ o := language = v.language.query ∧ o = some v.actual }
  dynamicExpression _ _ := v.dynamicExpression = true
  readsXMLDatabase _ _ := v.readsXMLDatabase = true

theorem Observation.checked (v : Observation) (l : Language) : Violation l v.model () ↔
    v.external = true ∧ v.special = true ∧ v.actual ≠ v.intended ∧
      v.language.query = l.query ∧ v.dynamicExpression = true ∧ v.readsXMLDatabase = true := by
  simp [Violation, InjectionInContext, SpecialElementChange, Model.applies, Observation.model, and_assoc]
  exact fun _ _ _ lang _ _ => lang.symm

instance (v : Observation) (l : Language) : Decidable (Violation l v.model ()) :=
  decidable_of_iff _ (v.checked l).symm

def changed (l : Language) : Observation := ⟨l,true,true,true,true,["first"],["second"]⟩

def unobservedXML (v : Observation) : XMLConstruction.Model Unit Unit (List String) :=
  ⟨v.model.query.elements, fun _ _ => False, fun _ _ _ _ => False⟩

theorem no_xml_endpoint (l : Language) : Violation l (changed l).model () ∧
    ¬ XMLInjection (unobservedXML (changed l)) () := by
  constructor
  · exact ((changed l).checked l).2 ⟨rfl,rfl,by change ["second"] ≠ ["first"]; decide,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,missing,_⟩
    exact missing

end CWE.XMLQuery
