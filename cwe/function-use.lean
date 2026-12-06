/-! Function risk is quantified over approved interface-admissible uses and
execution environments. Admissibility describes valid signature/mode choices,
not safety itself. Actual invocation evidence is separate from possible runs.
Every classification is scoped to the host-approved contract and environment;
it is not inferred from a function's name or an arbitrary dangerous label. -/
namespace CWE

structure FunctionContract (Function : Type u) (Usage : Type v) (Environment : Type w) (Outcome : Type x) where
  admissible : Function → Usage → Prop
  environment : Function → Usage → Environment → Prop
  executes : Function → Usage → Environment → Outcome → Prop
  safe : Function → Usage → Environment → Outcome → Prop

abbrev FunctionContract.PossibleViolation
    (m : FunctionContract Function Usage Environment Outcome) (function : Function) (usage : Usage) : Prop :=
  ∃ environment outcome, m.environment function usage environment ∧
    m.executes function usage environment outcome ∧ ¬ m.safe function usage environment outcome

abbrev FunctionContract.SafeUse
    (m : FunctionContract Function Usage Environment Outcome) (function : Function) (usage : Usage) : Prop :=
  m.admissible function usage ∧
    (∃ environment outcome, m.environment function usage environment ∧ m.executes function usage environment outcome) ∧
      ∀ environment outcome, m.environment function usage environment →
        m.executes function usage environment outcome → m.safe function usage environment outcome

abbrev FunctionContract.InherentlyDangerous
    (m : FunctionContract Function Usage Environment Outcome) (function : Function) : Prop :=
  (∃ usage, m.admissible function usage) ∧
    ∀ usage, m.admissible function usage → m.PossibleViolation function usage

abbrev FunctionContract.PotentiallyDangerous
    (m : FunctionContract Function Usage Environment Outcome) (function : Function) : Prop :=
  (∃ usage, m.SafeUse function usage) ∧
    ∃ usage, m.admissible function usage ∧ m.PossibleViolation function usage

theorem safeUse_excludes_inherentDanger
    {m : FunctionContract Function Usage Environment Outcome} {function usage}
    (safe : m.SafeUse function usage) : ¬ m.InherentlyDangerous function := by
  rintro ⟨_, all⟩
  rcases all usage safe.1 with ⟨environment, outcome, allowed, executed, violated⟩
  exact violated (safe.2.2 environment outcome allowed executed)

theorem potentiallyDangerous_excludes_inherentlyDangerous
    {m : FunctionContract Function Usage Environment Outcome} {function}
    (potential : m.PotentiallyDangerous function) : ¬ m.InherentlyDangerous function := by
  rcases potential.1 with ⟨usage, safe⟩
  exact safeUse_excludes_inherentDanger safe

theorem inherentlyDangerous_excludes_potentiallyDangerous
    {m : FunctionContract Function Usage Environment Outcome} {function}
    (inherent : m.InherentlyDangerous function) : ¬ m.PotentiallyDangerous function :=
  fun potential => potentiallyDangerous_excludes_inherentlyDangerous potential inherent

structure FunctionUse (Request : Type u) (Function : Type v) (Usage : Type w)
    (Environment : Type x) (Outcome : Type y) where
  contract : FunctionContract Function Usage Environment Outcome
  inScope : Request → Prop
  invokes : Request → Function → Usage → Environment → Outcome → Prop

/-- Keep the actual function, operands, environment and outcome together when
a rule inspects a particular operand or return value. -/
abbrev FunctionUse.InvokedWith
    (m : FunctionUse Request Function Usage Environment Outcome)
    (request : Request) (function : Function) (usage : Usage) (environment : Environment) (outcome : Outcome) : Prop :=
  m.invokes request function usage environment outcome ∧ m.contract.environment function usage environment ∧
    m.contract.executes function usage environment outcome

abbrev FunctionUse.ObservedWith
    (m : FunctionUse Request Function Usage Environment Outcome) (request : Request)
    (condition : Function → Usage → Prop) : Prop :=
  m.inScope request ∧ ∃ function usage environment outcome,
    m.InvokedWith request function usage environment outcome ∧ condition function usage

abbrev FunctionUse.ObservedCall
    (m : FunctionUse Request Function Usage Environment Outcome) (request : Request) (function : Function) : Prop :=
  ∃ usage environment outcome, m.invokes request function usage environment outcome ∧
    m.contract.admissible function usage ∧ m.contract.environment function usage environment ∧
      m.contract.executes function usage environment outcome

abbrev FunctionUse.UnsafeCall
    (m : FunctionUse Request Function Usage Environment Outcome) (request : Request) : Prop :=
  m.inScope request ∧ ∃ function usage environment outcome,
    m.invokes request function usage environment outcome ∧ m.contract.admissible function usage ∧
      m.contract.environment function usage environment ∧ m.contract.executes function usage environment outcome ∧
        ¬ m.contract.safe function usage environment outcome

end CWE
