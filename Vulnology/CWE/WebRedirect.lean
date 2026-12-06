import Vulnology.CWE.ExternalReference

namespace CWE.WebRedirect

/-- A web response uses the supplied URL as its actual redirect destination.
Here externallyControlled means that the web user controls the accepted link.
Externality compares origins. The independent intended sphere permits deliberate
external redirects when that is the product's policy. -/
structure Destination (Invocation Name Site : Type) where
  links : ControlledReference Invocation Name Site
  web : Invocation → Prop
  externalSite : Invocation → Site → Prop

/-- One actual web-handler invocation. The continuation records the first
additional application operation after sending the redirect and before exiting
this invocation. A framework write or a later invocation is outside this field. -/
structure HandlerRun (Location Operation : Type) where
  sent : Option Location
  firstAfterSend : Option Operation

end CWE.WebRedirect

namespace CWE

def URLRedirectionToUntrustedSite (m : WebRedirect.Destination O N R) (o : O) : Prop :=
  m.web o ∧ ∃ n r, m.links.crosses o n r ∧ m.externalSite o r

def ExecutionAfterRedirect (run : WebRedirect.HandlerRun L S) : Prop :=
  run.sent.isSome = true ∧ run.firstAfterSend.isSome = true

theorem WebRedirect.to_other_sphere {m : WebRedirect.Destination O N R} {o}
    (bad : URLRedirectionToUntrustedSite m o) : ExternallyControlledReferenceToAnotherSphere m.links o := by
  obtain ⟨_, n, r, crosses, _⟩ := bad
  exact ⟨n, r, crosses⟩

theorem WebRedirect.terminal (target : Option L) : ¬ ExecutionAfterRedirect (⟨target, none⟩ : WebRedirect.HandlerRun L S) :=
  fun x => by cases x.2

end CWE
