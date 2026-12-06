/-! Shared message-boundary semantics. An interpretation includes parse failure
(`none`); injection does not require successful exploitation. Host-approved
grammars, security properties and sink contexts remain explicit inputs. -/
namespace CWE

universe u v w z

structure MessageFlow (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  inScope : Input → Prop
  produced : Input → Wire → Prop
  interpret : Wire → Option Meaning → Prop
  acceptable : Input → Meaning → Prop

def MessageFlow.SafeResult (m : MessageFlow Input Wire Meaning)
    (input : Input) : Option Meaning → Prop
  | none => False
  | some meaning => m.acceptable input meaning

structure SpecialElementFlow (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  flow : MessageFlow Input Wire Meaning
  received : Input → Prop
  externallyInfluenced : Input → Prop
  constructed : Input → Prop
  special : Input → Wire → Prop
  intended : Input → Option Meaning → Prop

structure OutputEncoding (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Shape : Type z) where
  flow : MessageFlow Input Wire Meaning
  structureOf : Option Meaning → Option Shape
  intendedStructure : Input → Shape

inductive CommandLanguage where
  | operatingSystem
  | other (name : String)
  deriving DecidableEq

structure CommandFlow (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  elements : SpecialElementFlow Input Wire Meaning
  language : Input → CommandLanguage
  interpretCommand : CommandLanguage → Wire → Option Meaning → Prop

inductive QueryLanguage where
  | sql
  | other (name : String)
  deriving DecidableEq

structure QueryFlow (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  elements : SpecialElementFlow Input Wire Meaning
  accessesDataStore : Input → Wire → Prop
  language : Input → QueryLanguage
  interpretQuery : QueryLanguage → Wire → Option Meaning → Prop

inductive CodeUse where
  | generated
  | dynamicEvaluation
  | savedExecutable
  deriving DecidableEq

structure CodeFlow (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  elements : SpecialElementFlow Input Wire Meaning
  use : Input → CodeUse
  reaches : Input → Wire → CodeUse → Prop

end CWE
