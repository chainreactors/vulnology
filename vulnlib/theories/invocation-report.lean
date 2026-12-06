namespace Witness

inductive InvocationReport (Request : Type) (Result Observation : Request → Type) (Audit : Type) where
  | executed (request : Request) (record : Result request × List Audit)
  | observed (request : Request) (record : Observation request × List Audit)

namespace InvocationReport

variable {Request Audit : Type} {Result Observation : Request → Type}

def fromExecution (implementation : (input : Request) → List Audit → Result input × List Audit)
    (input : Request) (history : List Audit) : InvocationReport Request Result Observation Audit :=
  .executed input (implementation input history)

def request : InvocationReport Request Result Observation Audit → Request
  | .executed input _ | .observed input _ => input

def Supports (reported : Request → List Audit → InvocationReport Request Result Observation Audit)
    (contract : ((input : Request) → List Audit → Result input × List Audit) → Prop) : Prop :=
  ∃ implementation, (∀ input history, reported input history = .executed input (implementation input history)) ∧
    contract implementation

theorem supports_of_agreement {reported : Request → List Audit → InvocationReport Request Result Observation Audit}
    {contract : ((input : Request) → List Audit → Result input × List Audit) → Prop}
    {implementation : (input : Request) → List Audit → Result input × List Audit}
    (agreement : ∀ input history, reported input history = .executed input (implementation input history))
    (conforms : contract implementation) : Supports reported contract :=
  ⟨implementation, agreement, conforms⟩

end InvocationReport
end Witness
