import Vulnology.Theories.Material
import Vulnology.Theories.RequiredSpecification

namespace CWE.CallerSpecification

/-- The authority for a requirement is independently established, not inferred
from the source language or a document filename. -/
inductive Origin where
  | language | environment | framework | protocol | platform
  deriving DecidableEq, Lean.FromJson

structure Standard where
  origin : Origin
  name : String
  version : String
  deriving DecidableEq, Lean.FromJson

abbrev Model (Context : Type u) (Subject : Type v) (Scenario : Type w)
    (Outcome : Type x) (Specification : Type y) :=
  SpecifiedBehavior.RequiredModel Context Subject Scenario Outcome Origin Specification

end CWE.CallerSpecification
