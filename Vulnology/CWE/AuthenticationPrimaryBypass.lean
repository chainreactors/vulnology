import Vulnology.CWE.AuthenticationAlgorithmModel
import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.CWE.AuthenticationOutcome

/-! A sound authentication algorithm and the surrounding admission mechanism.
A separate primary weakness is specified on implementation state, independently
of authentication outcomes. Repair runs the SAME mechanism with the SAME context
and input, changes only that primary state, and preserves an approved frame.
An unauthenticated admission need not establish or even claim an identity. -/
namespace CWE

structure PrimaryAuthenticationMechanism (Context : Type u) (Input : Type v)
    (Identity : Type w) (Evidence : Type x) (Actor : Type y)
    (State : Type z) (Cause : Type a) (Output : Type b) where
  algorithm : AuthenticationAlgorithm Context Input (Option Bool)
  execution : AuthenticationExecution (Context × Input) Identity Evidence Actor
  state : Context → Input → State
  run : Context → Input → State → Output
  evaluated : Output → Option Input
  outcome : Output → AuthenticationOutcome Identity
  admits : Output → Prop
  primary : Cause → State → Prop
  repair : Cause → State → State
  preserves : Cause → State → State → Prop
  actualCheck : ∀ context input,
    execution.authentication.check (context, input) = (outcome (run context input (state context input))).check

variable {Context : Type u} {Input : Type v} {Identity : Type w} {Evidence : Type x}
  {Actor : Type y} {State : Type z} {Cause : Type a} {Output : Type b}

abbrev PrimaryAuthenticationMechanism.SoundAlgorithm
    (m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output)
    (context : Context) : Prop :=
  ∀ input, m.algorithm.inputAllowed context input →
    Decision.Sound (m.execution.authentication.Proven (context, input)) (m.algorithm.implementation context input)

/-- A recorded algorithm call is evaluated faithfully, including transformed
inputs; absence is recorded as no call/no check. Soundness covers every approved
algorithm input, not only the one on which a bypass happened. -/
abbrev PrimaryAuthenticationMechanism.FaithfulCalls
    (m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output)
    (context : Context) : Prop :=
  ∀ input state, m.algorithm.inputAllowed context input →
    match m.evaluated (m.run context input state) with
    | none => (m.outcome (m.run context input state)).check = none
    | some evaluated => m.algorithm.inputAllowed context evaluated ∧
        (m.outcome (m.run context input state)).check = m.algorithm.implementation context evaluated

/-- The frame must describe the state components unaffected by this primary
repair. It is an approved state relation, not an assertion that bypass occurred. -/
abbrev PrimaryAuthenticationMechanism.RepairedState
    (m : PrimaryAuthenticationMechanism Context Input Identity Evidence Actor State Cause Output)
    (context : Context) (input : Input) (cause : Cause) : State :=
  m.repair cause (m.state context input)

end CWE
