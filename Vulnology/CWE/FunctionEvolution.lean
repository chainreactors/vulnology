import Vulnology.Mod.FunctionUse

/-! Function evolution reuses actual invocation, environment and execution
evidence. Platform/version identity and implementation descriptions are
independently approved. Descriptions represent observable implementation
contracts (including a known absent function), not platform name strings.
Unknown observations must be rejected by source adapters, never described as
a known absent implementation. Deprecation is contextual and separate from
safety, inconsistency and unguaranteed reliance. -/
namespace CWE

structure FunctionEvolution (Request : Type u) (Function : Type v) (Usage : Type w)
    (Environment : Type x) (Outcome : Type y) (Platform : Type z) (Implementation : Type a) where
  use : FunctionUse Request Function Usage Environment Outcome
  platform : Environment → Platform
  deployment : Function → Platform → Prop
  implementation : Function → Platform → Implementation
  obsolete : Function → Platform → Prop

abbrev FunctionEvolution.Invoked
    (m : FunctionEvolution Request Function Usage Environment Outcome Platform Implementation)
    (request : Request) (function : Function) (usage : Usage) (environment : Environment) (outcome : Outcome) : Prop :=
  m.use.invokes request function usage environment outcome ∧
    m.use.contract.environment function usage environment ∧
      m.use.contract.executes function usage environment outcome

end CWE
