import Vulnology.CWE.ObjectFinalization

namespace VulnologyTests.Proofs.ObjectFinalization

theorem case_1091_same_lifetime_later_associated_call : (
open CWE in ∀ {O F : Type} {h : ObjectFinalization O F} {o : O} {i : Nat}, ∀ f ∈ h.associated o, ObjectAction.invoke o f ∈ h.actions.drop (i+1) → ¬ UseOfObjectWithoutInvokingDestructor h o i
) :=
@CWE.ObjectFinalization.later_call_excludes

theorem case_1091_other_receiver_or_routine : (
open CWE in UseOfObjectWithoutInvokingDestructor (⟨[.access 0,.invoke 1 3,.invoke 0 9],fun _ => [3]⟩ : ObjectFinalization Nat Nat) 0 0
) :=
by decide

theorem case_1091_no_associated_routine : (
open CWE in ∀ {O F : Type} {h : ObjectFinalization O F} {o : O} {i : Nat}, h.associated o = [] → ¬ UseOfObjectWithoutInvokingDestructor h o i
) :=
fun empty bad => bad.2.1 empty

end VulnologyTests.Proofs.ObjectFinalization
