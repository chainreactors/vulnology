import Vulnology.CWE.PortBindingParents

namespace CWE.PortBindingPolicy.Examples

def sample (socket : Bool) : PortLease Bool Unit Unit :=
  ⟨socket,(),(),NetworkAddress.other "calendar" "north",⟨1200,by decide,by decide⟩,1,4⟩
def approval : PortBindingPolicy Bool Bool Unit Unit := ⟨sample,fun _ _ a b => a = b,fun _ _ => True⟩
theorem joint : MultipleBindsToSamePort approval false true :=
  ⟨trivial,Bool.noConfusion,⟨rfl,rfl,rfl,rfl⟩,by decide⟩

def noneObserved : Operations Bool Unit Bool := ⟨fun _ => none,fun _ => ()⟩
def actual : Operations Bool Unit Bool := ⟨some,fun _ => ()⟩

theorem approval_without_occurrences : MultipleBindsToSamePort approval false true ∧
    ¬ MultipleOperationsInSingleOperationContext (occurrences approval false true noneObserved (fun _ => True)) () () true := by
  refine ⟨joint,?_⟩
  rintro ⟨_,⟨_,observed⟩,_⟩
  rcases observed with ⟨impossible,_⟩ | ⟨impossible,_⟩ <;> cases impossible

theorem approved_phase : MultipleBindsToSamePort approval false true ∧
    ¬ OperationInWrongPhase (phases approval false true actual (fun _ _ => True) (fun _ _ => False)) () true :=
  ⟨joint,fun h => (ResourcePhasePolicy.single_wrongPhase_iff ..).mp h |>.2.2⟩

theorem repeatable_reservations : ¬ MultipleOperationsInSingleOperationContext
    (occurrences approval false true actual (fun _ => False)) () () true :=
  repeatable_excludes_singleOperationViolation (fun h => h)

def noTraffic : PortServiceObservation Bool Unit Unit := ⟨fun _ _ _ => True,fun _ => none,fun _ => none,fun _ => none⟩

theorem allowed_without_service_discrepancy : MultipleBindsToSamePort approval false true ∧
    ¬ noTraffic.discrepancy false true () := ⟨joint,PortServiceObservation.no_delivery rfl⟩

end CWE.PortBindingPolicy.Examples
