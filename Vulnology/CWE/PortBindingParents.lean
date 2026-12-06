import Vulnology.CWE.PortBindingPolicy
import Vulnology.CWE.CWE675SingleOperation
import Vulnology.CWE.CWE666ResourcePhase

namespace CWE.PortBindingPolicy

variable {Q S N T R E : Type}

/-- An observed occurrence has one request identity and one resource lifetime.
These observations are supplied separately from the static admission policy. -/
structure Operations (Request Resource Occurrence : Type) where
  observed : Occurrence → Option Request
  resource : Request → Resource

def performed (p : PortBindingPolicy Q S N T) (a b : Q) (ops : Operations Q R E) (r : R) (e : E) : Prop :=
  MultipleBindsToSamePort p a b ∧
    ((ops.observed e = some a ∧ ops.resource a = r) ∨ (ops.observed e = some b ∧ ops.resource b = r))

def occurrences (p : PortBindingPolicy Q S N T) (a b : Q) (ops : Operations Q R E) (once : R → Prop) :
    OperationContext R Unit E := ⟨fun r _ => once r,fun r _ e => performed p a b ops r e⟩

theorem to_single_operation {p : PortBindingPolicy Q S N T} {a b} {ops : Operations Q R E} {r first second}
    {once : R → Prop} (allowed : MultipleBindsToSamePort p a b) (single : once r)
    (one : ops.observed first = some a) (two : ops.observed second = some b)
    (firstResource : ops.resource a = r) (secondResource : ops.resource b = r) :
    MultipleOperationsInSingleOperationContext (occurrences p a b ops once) r () second := by
  have distinct : first ≠ second := by
    intro equal
    subst second
    exact allowed.2.1 (congrArg (fun q => (p.lease q).socket) (Option.some.inj (one.symm.trans two)))
  exact ⟨single,⟨allowed,Or.inr ⟨two,secondResource⟩⟩,first,distinct,allowed,Or.inl ⟨one,firstResource⟩⟩

def phases (p : PortBindingPolicy Q S N T) (a b : Q) (ops : Operations Q R E)
    (scope forbidden : R → E → Prop) := ResourcePhasePolicy.single scope (performed p a b ops) forbidden

theorem to_wrong_phase {p : PortBindingPolicy Q S N T} {a b} {ops : Operations Q R E} {r e}
    {scope forbidden : R → E → Prop} (allowed : MultipleBindsToSamePort p a b) (actual : ops.observed e = some b)
    (resource : ops.resource b = r) (here : scope r e) (disallowed : forbidden r e) :
    OperationInWrongPhase (phases p a b ops scope forbidden) r e :=
  (ResourcePhasePolicy.single_wrongPhase_iff ..).mpr ⟨here,⟨allowed,Or.inr ⟨actual,resource⟩⟩,disallowed⟩

end CWE.PortBindingPolicy
