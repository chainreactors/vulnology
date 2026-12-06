import Vulnology.CWE.HibernateQuery

namespace VulnologyTests.Proofs.HibernateQuery

theorem case_564_dynamic_hql : (
open CWE CWE.Hibernate in (⟨.hql,.other "HQL",true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_564_dynamic_native_sql : (
open CWE CWE.Hibernate in (⟨.nativeSQL,.sql,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_564_internal_text : (
open CWE CWE.Hibernate in ¬ (⟨.hql,.other "HQL",false,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_564_not_executed : (
open CWE CWE.Hibernate in ¬ (⟨.hql,.other "HQL",true,false,true,true⟩ : Sample).finding
) :=
by decide

theorem case_564_fixed_statement : (
open CWE CWE.Hibernate in ¬ (⟨.nativeSQL,.sql,true,true,false,true⟩ : Sample).finding
) :=
by decide

theorem case_564_bound_value : (
open CWE CWE.Hibernate in ¬ (⟨.nativeSQL,.sql,true,true,true,false⟩ : Sample).finding
) :=
by decide

theorem case_564_other_grammar : (
open CWE CWE.Hibernate in ¬ (⟨.hql,.sql,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_564_separate_parameters : (
open CWE CWE.Hibernate in ∀ {I W M : Type} {m : Execution I W M} {i : I}, (∀ api w, m.executed i api w → ¬ m.userText i w) → ¬ HibernateQueryWithExternalInput m i
) :=
CWE.Hibernate.separate_parameters

theorem case_564_hql_distinct : (
open CWE CWE.Hibernate in API.hql.language ≠ QueryLanguage.sql
) :=
CWE.Hibernate.hql_is_distinct

theorem case_564_native_to_89 : (
open CWE CWE.Hibernate in ∀ {I W M : Type} {m : Execution I W M} {i w o}, Construction m i .nativeSQL w → SpecialElementChange m.query.elements i w o → m.query.interpretQuery .sql w o → SQLInjection m.query i
) :=
CWE.Hibernate.native_to_89

theorem case_564_hql_to_89 : (
open CWE CWE.Hibernate in ∀ {I H W M N : Type} {m : Execution I H M} {i h} (c : Construction m i .hql h) (s : SQLStage I H W N), s.query.language i = .sql → s.query.elements.flow.inScope i → s.query.elements.received i → s.query.elements.externallyInfluenced i → s.query.elements.constructed i → (Construction m i .hql h → ∃ w o, s.translated i h w ∧ s.query.accessesDataStore i w ∧ s.query.interpretQuery .sql w o ∧ SpecialElementChange s.query.elements i w o) → SQLInjection s.query i
) :=
CWE.Hibernate.hql_to_89

theorem case_564_without_changed_sql : (
open CWE CWE.Hibernate in let s : Sample := ⟨.nativeSQL,.sql,true,true,true,true⟩; s.finding ∧ ¬ SQLInjection s.model.query ()
) :=
CWE.Hibernate.construction_without_changed_sql

end VulnologyTests.Proofs.HibernateQuery
