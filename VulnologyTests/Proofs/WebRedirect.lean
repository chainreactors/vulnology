import Vulnology.CWE.WebRedirect

namespace VulnologyTests.Proofs.WebRedirect

theorem case_601_approved_sites : (
open CWE in ∀ (m : WebRedirect.Destination Unit Unit Unit), (∀ n r, m.links.reference.uses () n r → m.links.reference.intended () r) → ¬ URLRedirectionToUntrustedSite m ()
) :=
by intro m within wrong; exact m.links.contained () within (CWE.WebRedirect.to_other_sphere wrong)

theorem case_698_immediate_exit : (
open CWE in ∀ target : Option Unit, ¬ ExecutionAfterRedirect (⟨target,none⟩ : WebRedirect.HandlerRun Unit Unit)
) :=
CWE.WebRedirect.terminal

theorem case_698_no_response : (
open CWE in ¬ ExecutionAfterRedirect (⟨none,some ()⟩ : WebRedirect.HandlerRun Unit Unit)
) :=
by intro wrong; cases wrong.1

end VulnologyTests.Proofs.WebRedirect
