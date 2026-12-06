import Vulnology.CWE.CustomSchemeAuthorization
import Vulnology.CWE.CommunicationOrigin

namespace CWE.CustomScheme

theorem to_missing {h : Handler A} {auth : Authorization A}
    (bad : ImproperAuthorizationInHandlerForCustomURLScheme h)
    (applies : ∀ a, UnauthorizedAccess h.callers a → auth.Applies a)
    (enforced : ∀ a d, h.callers.effective a → auth.check a = some d → h.callers.intended a) :
    ∃ a, UnauthorizedAccess h.callers a ∧ MissingAuthorization auth a := by
  obtain ⟨_,_,a,wrong⟩ := bad
  refine ⟨a,wrong,applies a wrong,?_⟩
  cases check : auth.check a with
  | none => rfl
  | some d => exact False.elim (wrong.2.1 (enforced a d wrong.2.2 check))

theorem to_origin {h : Handler A} {m : IncomingChannel R C A P} {r : R} {c : C}
    (bad : ImproperAuthorizationInHandlerForCustomURLScheme h)
    (established : ∀ a, UnauthorizedAccess h.callers a → m.establishedFor r c a)
    (validation : ∀ a, UnauthorizedAccess h.callers a → m.origin.validation.Applies (r,c,a))
    (ownership : ∀ a, m.origin.validSource (r,c,a) (m.origin.source (r,c,a)) → h.callers.intended a)
    (admitted : ∀ a, h.callers.effective a → m.origin.site.check (r,c,a) ≠ some false) :
    ∃ a, UnauthorizedAccess h.callers a ∧ ImproperVerificationOfSourceOfCommunicationChannel m r c a := by
  obtain ⟨_,_,a,wrong⟩ := bad
  refine ⟨a,wrong,established a wrong,validation a wrong,?_⟩
  rintro ⟨decision, performed, agrees⟩
  cases decision with
  | false => exact admitted a wrong.2.2 performed
  | true => exact wrong.2.1 (ownership a (agrees.mp rfl))

namespace Examples

def loose : Handler Unit := ⟨True,True,⟨fun _ => True,fun _ => False,fun _ => True,fun _ => True⟩⟩
def performed : Authorization Unit := ⟨loose.callers,fun _ => True,fun _ => some true⟩
def identified : IncomingChannel Unit Unit Unit Unit :=
  ⟨fun _ _ _ => True,⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true⟩,
    fun _ => (),fun _ _ => True⟩⟩
theorem unrestricted : ImproperAuthorizationInHandlerForCustomURLScheme loose :=
  ⟨trivial,trivial,(),trivial,id,trivial⟩
theorem check_present : ¬ MissingAuthorization performed () := fun h => Option.noConfusion h.2
theorem source_correct : ¬ ImproperVerificationOfSourceOfCommunicationChannel identified () () () :=
  fun h => h.2.2 ⟨true,rfl,⟨fun _ => trivial,fun _ => rfl⟩⟩

end Examples
end CWE.CustomScheme
