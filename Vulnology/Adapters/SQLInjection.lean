import Vulnology.Core.Verify
import Vulnology.CWE.NeutralizationModel

namespace Vulnology.Adapters.SQLInjection

open CWE Vulnology.Core

/-- Typed evidence for a SQL query construction and interpretation occurrence. -/
structure SQLInjectionEvidence where
  inScope : Bool
  received : Bool
  externallyInfluenced : Bool
  constructed : Bool
  containsSpecialElement : Bool
  accessesDataStore : Bool
  isSql : Bool
  preservesIntendedMeaning : Bool
  deriving DecidableEq, Repr

def SQLInjectionEvidence.toQueryFlow (e : SQLInjectionEvidence) : QueryFlow Unit Unit Unit where
  elements := {
    flow := {
      inScope := fun _ => e.inScope = true
      produced := fun _ _ => True
      interpret := fun _ _ => True
      acceptable := fun _ _ => e.preservesIntendedMeaning = true
    }
    received := fun _ => e.received = true
    externallyInfluenced := fun _ => e.externallyInfluenced = true
    constructed := fun _ => e.constructed = true
    special := fun _ _ => e.containsSpecialElement = true
    intended := fun _ _ => e.preservesIntendedMeaning = true
  }
  accessesDataStore := fun _ _ => e.accessesDataStore = true
  language := fun _ => if e.isSql then .sql else .other "non-sql"
  interpretQuery := fun _ _ _ => True

/-- CWE-89: SQL Injection. -/
def checkSQLInjection (e : SQLInjectionEvidence) : Bool :=
  e.inScope && e.received && e.externallyInfluenced && e.constructed &&
    e.containsSpecialElement && e.accessesDataStore && e.isSql && !e.preservesIntendedMeaning

theorem checkSQLInjection_sound (e : SQLInjectionEvidence) :
    checkSQLInjection e = true ↔ SQLInjection e.toQueryFlow () := by
  cases e with
  | mk inScope recv ext cons spec ds sql pres =>
    cases inScope <;> cases recv <;> cases ext <;> cases cons <;>
      cases spec <;> cases ds <;> cases sql <;> cases pres <;>
      simp [checkSQLInjection, SQLInjection, QueryInjection, InjectionInContext,
        SpecialElementChange, SQLInjectionEvidence.toQueryFlow]

instance : DecidableWeakness SQLInjectionEvidence (fun e => SQLInjection e.toQueryFlow ()) where
  check := checkSQLInjection
  sound := checkSQLInjection_sound

theorem lift_89_to_943 {e : SQLInjectionEvidence} (h : SQLInjection e.toQueryFlow ()) :
    QueryInjection e.toQueryFlow () :=
  sqlInjection_implies_queryInjection h

theorem lift_943_to_74 {e : SQLInjectionEvidence} (h : QueryInjection e.toQueryFlow ()) :
    DownstreamInjection e.toQueryFlow.elements () :=
  injectionInContext_implies_downstreamInjection h

theorem lift_74_to_138 {e : SQLInjectionEvidence} (h : DownstreamInjection e.toQueryFlow.elements ()) :
    ImproperSpecialElementNeutralization e.toQueryFlow.elements () :=
  h.1

end Vulnology.Adapters.SQLInjection
