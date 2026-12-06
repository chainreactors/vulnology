import Vulnology.CWE.WebTransport
import Vulnology.CWE.DataProtectionModel

namespace CWE.WebTransport

structure ChannelReview where
  sensitive : Bool
  critical : Bool
  clearRepresentation : Bool
  recoverable : Bool
  observable : Bool
  authorized : Bool

def Exchange.disclosure (e : Exchange) (policy : ChannelReview) : DataDisclosure Unit Unit Unit Unit Unit Unit where
  handling := {
    inScope := fun _ => e.enterpriseApplication = true ∧ e.throughConfiguration = true
    reached := fun _ => e.outcome ≠ .notDelivered
    information := fun _ => ()
    artifact := fun _ => if e.outcome = .notDelivered then none else some ((),.transmitted ())
    carries := fun _ _ => True
    sensitive := fun _ => policy.sensitive = true
    critical := fun _ => policy.critical = true
    encryptedBefore := fun _ _ _ _ => e.outcome = .encryptedTransport ∨ e.payloadEncrypted = true
    cleartext := fun _ _ => e.outcome.unencrypted = true ∧ e.payloadEncrypted = false ∧ policy.clearRepresentation = true
    cleartext_not_encrypted := by intro _ _ _ _; cases e.outcome <;> cases e.payloadEncrypted <;> simp [Outcome.unencrypted] }
  canRecover := fun _ _ _ => policy.recoverable = true
  canObserve := fun _ _ _ => policy.observable = true
  authorized := fun _ _ => policy.authorized = true

theorem to_319 (e : Exchange) (p : ChannelReview) (bad : J2EETransmissionWithoutEncryption e)
    (relevant : p.sensitive = true ∨ p.critical = true) (readable : p.clearRepresentation = true) (observable : p.observable = true)
    (denied : p.authorized = false) : CleartextTransmissionOfSensitiveData (e.disclosure p) () := by
  obtain ⟨app, configured, clear, payload⟩ := bad
  have reached : e.outcome ≠ .notDelivered := by
    intro h
    rw [h] at clear
    cases clear
  exact ⟨(),(),(),⟨⟨app,configured⟩,reached,by simp [Exchange.disclosure,reached],trivial⟩,
    relevant,⟨clear,payload,readable⟩,observable,by simp [Exchange.disclosure,denied]⟩

def publicPage : Exchange := ⟨true,true,.clear,false⟩
def publicChannel : ChannelReview := ⟨false,false,true,false,true,false⟩

theorem public_page_without_319 : J2EETransmissionWithoutEncryption publicPage ∧
    ¬ CleartextTransmissionOfSensitiveData (publicPage.disclosure publicChannel) () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,relevant,_⟩
  cases relevant <;> contradiction

end CWE.WebTransport
