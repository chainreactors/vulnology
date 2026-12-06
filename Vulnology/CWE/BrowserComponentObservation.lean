import Vulnology.Theories.Material
import Vulnology.CWE.ComponentInclusion
import Vulnology.CWE.BrowserComponentTrace

namespace CWE.BrowserComponent

inductive Criterion where | intendedSource | trustedSupplier
  deriving Lean.FromJson, DecidableEq

structure Review extends Binding where
  criterion : Criterion
  decision : Option Bool
  deriving Lean.FromJson

structure Evidence where
  origin : String
  asset : String
  realm : Option String
  decision : Bool

def Evidence.inclusion (e : Evidence) : ComponentInclusion String String :=
  ⟨e.origin,e.asset,e.realm.isSome = true⟩

def inspect (criterion : Criterion) (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let o ← observe r source sr rr a.toBinding "witness-web-inclusion/1" none
  if a.criterion != criterion then throw .differentCriterion
  return ⟨o.origin,o.asset,o.realm,← CheckedInput.require .unknownDecision a.decision⟩

end CWE.BrowserComponent
