import Vulnology.CWE.EnterpriseBeanRules

namespace CWE.BeanDevice

inductive Kind where | graphics | fileSystem
  deriving DecidableEq

inductive API where | awtSwing | javaIO | resourceManager
  deriving DecidableEq

/-- The purpose of a particular invocation, independent of its result. -/
inductive Purpose where
  | displayOutput | keyboardInput | offscreenImage | syntheticEvent
  | file | directory | memoryStream | lexicalPath | managedConnection
  deriving DecidableEq

structure Operation where
  api : API
  purpose : Purpose
  deriving DecidableEq

def Operation.matches (op : Operation) (k : Kind) : Bool :=
  match k, op.api, op.purpose with
  | .graphics, .awtSwing, .displayOutput | .graphics, .awtSwing, .keyboardInput => true
  | .fileSystem, .javaIO, .file | .fileSystem, .javaIO, .directory => true
  | _, _, _ => false

structure Model (C S T : Type) where
  component : C → EnterpriseCalls.Component
  governs : C → CallerSpecification.Standard → Prop
  attempts : ProhibitedCode.Use C S T → Operation → Prop

def Model.attempted (m : Model C S T) (k : Kind) (use : ProhibitedCode.Use C S T) : Prop :=
  ∃ op, m.attempts use op ∧ op.matches k = true

def Model.violation [DecidableEq C] [DecidableEq T] (m : Model C S T) (k : Kind)
    (spec : CodeUseSpecification.Model C S T) (use : ProhibitedCode.Use C S T) : Prop :=
  EnterpriseBean.violates (fun c => m.component c ≠ .standalone) (fun c => m.component c = .enterpriseBean)
    m.governs (m.attempted k) spec use

theorem Model.to_695 [DecidableEq C] [DecidableEq T] {m : Model C S T} {k : Kind}
    {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}
    (bad : m.violation k spec use) (entered : use ∈ spec.uses) :
    UseOfLowLevelFunctionality spec (m.attempted k) := EnterpriseBean.to_695 bad entered

end CWE.BeanDevice

namespace CWE

def EJBUseOfAWTSwing [DecidableEq C] [DecidableEq T] (m : BeanDevice.Model C S T)
    (spec : CodeUseSpecification.Model C S T) (use : ProhibitedCode.Use C S T) :=
  m.violation .graphics spec use

def EJBUseOfJavaIO [DecidableEq C] [DecidableEq T] (m : BeanDevice.Model C S T)
    (spec : CodeUseSpecification.Model C S T) (use : ProhibitedCode.Use C S T) :=
  m.violation .fileSystem spec use

end CWE
