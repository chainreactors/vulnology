import Vulnology.Theories.Material
import Vulnology.CWE.NeutralizationModel

namespace CWE.DirectoryQuery

/-- Canonical identity of the LDAP interpretation already used by the
generic query-language profile. -/
abbrev language : QueryLanguage := .other "LDAP"

end CWE.DirectoryQuery

namespace CWE

variable {I W M : Type}

abbrev LDAPInjection (q : QueryFlow I W M) (i : I) : Prop :=
  QueryInjection q i ∧ q.language i = DirectoryQuery.language

namespace DirectoryQuery

theorem to_943 {q : QueryFlow I W M} {i} (h : LDAPInjection q i) : QueryInjection q i := h.1

theorem upstream_special_change {q : QueryFlow I W M} {i} (h : LDAPInjection q i) :
    ImproperSpecialElementNeutralization q.elements i :=
  (injectionInContext_implies_downstreamInjection h.1).1

structure Equality where
  «attribute» : String
  value : String
  deriving DecidableEq, Lean.FromJson

/-- The abstract definition permits arbitrary downstream query meanings.
This bounded observer interprets one equality assertion and the no-query case. -/
structure Assessment where
  external : Bool
  special : Bool
  constructed : Bool
  downstream : Bool
  intended : Option Equality
  decoded : Option Equality

def Assessment.query (e : Assessment) (lang : QueryLanguage) : QueryFlow Unit Unit Equality where
  elements := {
    flow := ⟨fun _ => True,fun _ _ => e.constructed = true,fun _ o => o = e.decoded,fun _ v => some v = e.intended⟩
    received _ := True
    externallyInfluenced _ := e.external = true
    constructed _ := e.constructed = true
    special _ _ := e.special = true
    intended _ o := o = e.intended }
  accessesDataStore _ _ := e.downstream = true
  language _ := lang
  interpretQuery l _ o := l = lang ∧ o = e.decoded

theorem Assessment.query_iff (e : Assessment) (lang : QueryLanguage) :
    QueryInjection (e.query lang) () ↔
    e.external = true ∧ e.constructed = true ∧ e.special = true ∧ e.decoded ≠ e.intended ∧ e.downstream = true := by
  simp [QueryInjection,InjectionInContext,SpecialElementChange,Assessment.query,and_assoc]

instance (e : Assessment) (lang : QueryLanguage) : Decidable (LDAPInjection (e.query lang) ()) := by
  unfold LDAPInjection
  letI : Decidable (QueryInjection (e.query lang) ()) := decidable_of_iff _ (e.query_iff lang).symm
  infer_instance

def differentAssertion : Assessment :=
  ⟨true,true,true,true,some ⟨"name","A"⟩,some ⟨"category","A"⟩⟩

theorem other_query_language :
    QueryInjection (differentAssertion.query .sql) () ∧ ¬ LDAPInjection (differentAssertion.query .sql) () := by
  exact ⟨(differentAssertion.query_iff .sql).2 (by decide),fun x => QueryLanguage.noConfusion x.2⟩

end DirectoryQuery
end CWE
