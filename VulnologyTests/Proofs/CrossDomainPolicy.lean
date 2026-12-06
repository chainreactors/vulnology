import Vulnology.CWE.CrossDomainPolicy

namespace VulnologyTests.Proofs.CrossDomainPolicy

theorem cross_domain_policy_listed_untrusted : (
open CWE CWE.CrossDomainPolicy in PermissiveCrossDomainPolicy allowed.model ()
) :=
by decide

theorem cross_domain_policy_same_domain : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with target := "studio"}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_not_deployed : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with deployed := none}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_different_policy : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with deployed := some "alternative"}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_trusted : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with trust := some true}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_unreviewed : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with trust := none}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_different_peer_review : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with reviewed := "other"}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_different_checked_peer : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with checked := "other"}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_unlisted : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with listed := []}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_denied : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with permitted := some false}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

theorem cross_domain_policy_unknown_permission : (
open CWE CWE.CrossDomainPolicy in let a := {allowed with permitted := none}; ¬ PermissiveCrossDomainPolicy a.model ()
) :=
by decide

end VulnologyTests.Proofs.CrossDomainPolicy
