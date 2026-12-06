import Vulnology.CWE.NeutralizationModel

namespace CWE.Hibernate

inductive API where | hql | nativeSQL
  deriving DecidableEq

def API.language : API → QueryLanguage
  | .hql => .other "HQL"
  | .nativeSQL => .sql

/-- Wire is the statement submitted to Hibernate. Origin of query text is a
different relation from origin of values bound to its parameters. -/
structure Execution (Input Wire Meaning : Type) where
  query : QueryFlow Input Wire Meaning
  executed : Input → API → Wire → Prop
  dynamicText : Input → Wire → Prop
  userText : Input → Wire → Prop

variable {I W M : Type}

structure Construction (m : Execution I W M) (i : I) (api : API) (w : W) : Prop where
  inScope : m.query.elements.flow.inScope i
  received : m.query.elements.received i
  external : m.query.elements.externallyInfluenced i
  constructed : m.query.elements.constructed i
  produced : m.query.elements.flow.produced i w
  executed : m.executed i api w
  language : m.query.language i = api.language
  store : m.query.accessesDataStore i w
  dynamic : m.dynamicText i w
  text : m.userText i w

end CWE.Hibernate

namespace CWE
open Hibernate

variable {I H W M N : Type}

def HibernateQueryWithExternalInput (m : Execution I W M) (i : I) : Prop :=
  ∃ api w, Construction m i api w

namespace Hibernate

theorem separate_parameters {m : Execution I W M} {i}
    (boundOnly : ∀ api w, m.executed i api w → ¬ m.userText i w) :
    ¬ HibernateQueryWithExternalInput m i := by
  rintro ⟨api,w,c⟩
  exact boundOnly api w c.executed c.text

/-- A native SQL witness already identifies the upstream SQL wire. It still
needs an actual changed interpretation at that SQL sink to establish CWE-89. -/
theorem native_to_89 {m : Execution I W M} {i w o}
    (c : Construction m i .nativeSQL w)
    (changed : SpecialElementChange m.query.elements i w o)
    (read : m.query.interpretQuery .sql w o) : SQLInjection m.query i := by
  refine ⟨⟨c.inScope,c.received,c.external,c.constructed,w,o,changed,c.store,?_⟩,c.language⟩
  rwa [c.language]

/-- Keep the HQL wire and the SQL submitted to the store distinct. A host
supplies the actual translation for this occurrence and its downstream meaning. -/
structure SQLStage (Input HQL SQL Meaning : Type) where
  query : QueryFlow Input SQL Meaning
  translated : Input → HQL → SQL → Prop

theorem hql_to_89 {m : Execution I H M} {i h}
    (c : Construction m i .hql h) (s : SQLStage I H W N) (lang : s.query.language i = .sql)
    (scope : s.query.elements.flow.inScope i) (received : s.query.elements.received i)
    (external : s.query.elements.externallyInfluenced i) (constructed : s.query.elements.constructed i)
    (lowered : Construction m i .hql h → ∃ w o, s.translated i h w ∧ s.query.accessesDataStore i w ∧
      s.query.interpretQuery .sql w o ∧ SpecialElementChange s.query.elements i w o) :
    SQLInjection s.query i := by
  obtain ⟨w,o,_,store,read,changed⟩ := lowered c
  exact ⟨⟨scope,received,external,constructed,w,o,changed,store,lang.symm ▸ read⟩,lang⟩

structure Sample where
  api : API
  grammar : QueryLanguage
  external : Bool := true
  executes : Bool := true
  dynamic : Bool := true
  text : Bool := true

def Sample.model (s : Sample) : Execution Unit Unit Unit where
  query := {
    elements := {
      flow := ⟨fun _ => True, fun _ _ => True, fun _ o => o = some (), fun _ _ => True⟩
      received _ := True
      externallyInfluenced _ := s.external = true
      constructed _ := True
      special _ _ := False
      intended _ o := o = some () }
    accessesDataStore _ _ := True
    language _ := s.grammar
    interpretQuery l _ o := l = s.grammar ∧ o = some () }
  executed _ api _ := s.executes = true ∧ api = s.api
  dynamicText _ _ := s.dynamic = true
  userText _ _ := s.text = true

abbrev Sample.finding (s : Sample) := HibernateQueryWithExternalInput s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔
    s.external = true ∧ s.executes = true ∧ s.grammar = s.api.language ∧
    s.dynamic = true ∧ s.text = true := by
  constructor
  · rintro ⟨api,_,c⟩
    exact ⟨c.external,c.executed.1,c.executed.2 ▸ c.language,c.dynamic,c.text⟩
  · rintro ⟨ext,run,lang,d,t⟩
    exact ⟨s.api,(),⟨trivial,trivial,ext,trivial,trivial,⟨run,rfl⟩,lang,trivial,d,t⟩⟩

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

theorem construction_without_changed_sql :
    let s : Sample := ⟨.nativeSQL,.sql,true,true,true,true⟩
    s.finding ∧ ¬ SQLInjection s.model.query () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨⟨_,_,_,_,_,_,changed,_⟩,_⟩
  exact changed.2.1

theorem hql_is_distinct : API.hql.language ≠ QueryLanguage.sql := by decide

end Hibernate
end CWE
