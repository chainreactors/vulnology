import Vulnology.CWE.CookieCleartextModel
import Vulnology.Mod.BrowserStorageRuntime
import Vulnology.CWE.CookieCleartextRuntime

/-! Views reuse the exact current jar and committed historical snapshots.
A deleted cookie can remain historical without becoming currently readable. -/
namespace CWE.CookieCleartextRuntime
open BrowserStorageRuntime

def cleartextIn (cookie : Cookie) (information : Nat) : Prop :=
  ∃ carrier ∈ cookie.payload, DataProtectionProtocol.carries carrier information ∧ DataProtectionProtocol.cleartext carrier

def currentModel (execution : Execution) : CleartextCookieInformation Unit Cookie Nat where
  content := (persistentCookieModel execution).content
  stored := fun _ => cookieProduced execution
  cleartext := cleartextIn

def historicalModel (execution : Execution) : CleartextCookieInformation Nat Cookie Nat where
  content := (historicalPersistentCookieModel execution).content
  stored := fun occurrence cookie => execution.result.state.trace[occurrence]? = some (.cookieStored cookie)
  cleartext := cleartextIn

def execution (key : Nat) (repair : Bool) (request : Request) (policy : Policy)
    (bound : request.policy = some policy) : Execution :=
  ⟨false,if repair then adaptRequest key request else request,policy,
    evaluate key repair request,by cases repair <;> simpa [adaptRequest] using bound,rfl⟩

end CWE.CookieCleartextRuntime
