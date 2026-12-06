import Vulnology.Mod.RedirectRelations

namespace VulnologyTests.Proofs.RedirectRelations

theorem case_601_used_untrusted_user_link : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in URLRedirectionToUntrustedSite crossing ()
) :=
CWE.WebRedirect.Examples.transmitted

theorem case_601_approved_external_link : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ¬ URLRedirectionToUntrustedSite (link true true true true) ()
) :=
fun bad => Bool.noConfusion ((CWE.WebRedirect.Examples.link_iff _ _ _ _).mp bad).2.2.1

theorem case_601_unused_user_link : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ¬ URLRedirectionToUntrustedSite (link true false false true) ()
) :=
fun bad => Bool.noConfusion ((CWE.WebRedirect.Examples.link_iff _ _ _ _).mp bad).2.1

theorem case_601_fixed_external_site : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ¬ URLRedirectionToUntrustedSite (link false true false true) ()
) :=
fun bad => Bool.noConfusion ((CWE.WebRedirect.Examples.link_iff _ _ _ _).mp bad).1

theorem case_601_web_link_to_610 : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in URLRedirectionToUntrustedSite crossing () ∧ ExternallyControlledReferenceToAnotherSphere crossing.links ()
) :=
⟨CWE.WebRedirect.Examples.transmitted, CWE.WebRedirect.to_other_sphere CWE.WebRedirect.Examples.transmitted⟩

theorem case_601_outside_sphere_nonexternal_resource : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExternallyControlledReferenceToAnotherSphere nonweb.links () ∧ ¬ URLRedirectionToUntrustedSite nonweb ()
) :=
CWE.WebRedirect.Examples.other_resource

theorem case_610_uncontrolled_use_to_664 : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExternallyControlledReferenceToAnotherSphere crossing.links () ∧ ImproperResourceControl (lifecycle false) ()
) :=
⟨CWE.WebRedirect.to_other_sphere CWE.WebRedirect.Examples.transmitted, CWE.WebRedirect.Examples.loses_control⟩

theorem case_610_externally_named_yet_controlled : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExternallyControlledReferenceToAnotherSphere crossing.links () ∧ ¬ ImproperResourceControl (lifecycle true) ()
) :=
CWE.WebRedirect.Examples.maintained

theorem case_698_prohibited_resumption_to_705 : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExecutionAfterRedirect continued ∧ IncorrectControlFlowScoping (resume false).model ()
) :=
⟨CWE.WebRedirect.Examples.continued_after_send, CWE.WebRedirect.Examples.wrong_resume⟩

theorem case_698_independently_permitted_resume : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExecutionAfterRedirect continued ∧ ¬ IncorrectControlFlowScoping (resume true).model ()
) :=
CWE.WebRedirect.Examples.permitted_resume

theorem case_698_consistently_wrong_path_to_670 : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExecutionAfterRedirect continued ∧ AlwaysIncorrectControlFlowImplementation (program true)
) :=
⟨CWE.WebRedirect.Examples.continued_after_send, CWE.WebRedirect.Examples.always_continues⟩

theorem case_698_mixed_feasible_traversals : (
open CWE CWE.WebRedirect CWE.WebRedirect.Examples in ExecutionAfterRedirect continued ∧ ¬ AlwaysIncorrectControlFlowImplementation (program false)
) :=
CWE.WebRedirect.Examples.mixed_path

end VulnologyTests.Proofs.RedirectRelations
