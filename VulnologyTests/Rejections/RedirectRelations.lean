import VulnologyTests.Assert
import Vulnology.Mod.RedirectRelations

namespace VulnologyTests.Rejections.RedirectRelations

-- 601-unused-url-proves-redirect
expect_proof_error
example : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in URLRedirectionToUntrustedSite (link true false false true) ()
) :=
by apply (CWE.WebRedirect.Examples.link_iff _ _ _ _).mpr; exact ⟨rfl,rfl,rfl,rfl⟩

-- 698-redirect-implies-additional-code
expect_proof_error
example : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExecutionAfterRedirect stopped
) :=
by exact ⟨rfl,rfl⟩

end VulnologyTests.Rejections.RedirectRelations
