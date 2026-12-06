import Vulnology.CWE.WebLinkOpener

namespace VulnologyTests.Proofs.WebLinkOpener

theorem web_link_opener_permitted_critical_property : (
open CWE CWE.WebLinkOpener in WebLinkToUntrustedTargetWithOpenerAccess permitted.model ()
) :=
by decide

theorem web_link_opener_unpublished : (
open CWE CWE.WebLinkOpener in let a := {permitted with published := false}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_internal : (
open CWE CWE.WebLinkOpener in let a := {permitted with external := false}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_controlled : (
open CWE CWE.WebLinkOpener in let a := {permitted with controlled := some true}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_unknown_control : (
open CWE CWE.WebLinkOpener in let a := {permitted with controlled := none}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_trusted : (
open CWE CWE.WebLinkOpener in let a := {permitted with trusted := some true}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_unknown_trust : (
open CWE CWE.WebLinkOpener in let a := {permitted with trusted := none}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_no_opener : (
open CWE CWE.WebLinkOpener in let a := {permitted with opener := none}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_other_window : (
open CWE CWE.WebLinkOpener in let a := {permitted with opener := some "unrelated"}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_noncritical : (
open CWE CWE.WebLinkOpener in let a := {permitted with critical := false}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_read_only : (
open CWE CWE.WebLinkOpener in let a := {permitted with writable := some false}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

theorem web_link_opener_unknown_right : (
open CWE CWE.WebLinkOpener in let a := {permitted with writable := none}; ¬ WebLinkToUntrustedTargetWithOpenerAccess a.model ()
) :=
by decide

end VulnologyTests.Proofs.WebLinkOpener
