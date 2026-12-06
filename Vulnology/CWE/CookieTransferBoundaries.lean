import VulnologyExamples.SphereTransferExamples
import Vulnology.CWE.CookieOperationStorage
import Vulnology.CWE.CookieOperationClient
import Vulnology.CWE.CookieOperationTransfer
import Vulnology.CWE.SphereTransferLifecycle

namespace CWE.CookieTransferExamples

def operation : CookieOperation Unit Bool Bool Bool where
  user := ()
  cookie := True
  critical := True
  feasible _ := True
  setting := some
  performed _ := True
  effect := some
  validFor _ setting := some (setting == some false)

theorem invalid_setting : RelianceOnCookieWithoutUserValidation operation true := by
  exact ⟨trivial,trivial,trivial,rfl,false,by decide,trivial,trivial,true,false,rfl,rfl,by decide⟩

def ordinaryState : StoredState Unit (Option Bool) Unit Unit Unit where
  stored _ _ _ := True
  critical _ _ := False
  accessible _ _ _ _ := True
  permitted _ _ _ _ := some false

theorem ordinary_storage : RelianceOnCookieWithoutUserValidation operation true ∧
    ¬ ExternalControlOfCriticalStateData ordinaryState () :=
  ⟨invalid_setting,fun ⟨_,_,_,_,_,critical,_⟩ => critical⟩

theorem approved_transfer : RelianceOnCookieWithoutUserValidation operation true ∧
    ¬ IncorrectResourceTransferBetweenSpheres (SphereTransferExamples.transfer (operation.setting true) true) := by
  refine ⟨invalid_setting,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,denied⟩
  cases denied

/-- A server performs the publication locally. Its model has an actual
input and an effect, with no protection delegated to client code. -/
def localClient : ClientTrust Unit Unit Bool Unit where
  security := {
    input := ⟨fun _ => True,fun _ => True,fun _ _ => true,fun _ _ => True,fun _ _ => none,fun _ _ => True⟩
    required := fun _ => True
    actor := fun _ => ()
    untrusted := fun _ _ => True
    canModify := fun _ _ _ _ => False
    modified := fun _ _ _ _ => False
    permitted := fun _ input => input () = false
    effect := fun _ input => operation.performed (input ())
  }
  protectsServer _ := False
  clientCode _ _ := False
  clientCheck _ _ := none

theorem local_enforcement : RelianceOnCookieWithoutUserValidation operation true ∧
    ¬ ClientSideEnforcementOfServerSideSecurity localClient () :=
  ⟨invalid_setting,fun h => h.2.1⟩

end CWE.CookieTransferExamples
