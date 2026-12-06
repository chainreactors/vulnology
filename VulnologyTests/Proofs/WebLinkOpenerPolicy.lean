import Vulnology.CWE.WebLinkOpenerPolicy

namespace VulnologyTests.Proofs.WebLinkOpenerPolicy

theorem web_link_opener_standard_blank : (
open CWE CWE.WebLinkOpener in isolatesNew "_BLANK" [] true = true
) :=
by decide

theorem web_link_opener_legacy_blank : (
open CWE CWE.WebLinkOpener in isolatesNew "_blank" [] false = false
) :=
by decide

theorem web_link_opener_explicit_opt_in : (
open CWE CWE.WebLinkOpener in isolatesNew "_blank" ["opener"] true = false
) :=
by decide

theorem web_link_opener_explicit_isolation : (
open CWE CWE.WebLinkOpener in isolatesNew "_blank" ["OpEnEr", "NoOpEnEr"] true = true
) :=
by decide

theorem web_link_opener_no_referrer : (
open CWE CWE.WebLinkOpener in isolatesNew "editionView" ["noreferrer"] false = true
) :=
by decide

theorem web_link_opener_unisolated_name : (
open CWE CWE.WebLinkOpener in isolatesNew "editionView" [] true = false
) :=
by decide

theorem web_link_opener_unrelated_relation : (
open CWE CWE.WebLinkOpener in isolatesNew "_self" ["external"] true = false
) :=
by decide

end VulnologyTests.Proofs.WebLinkOpenerPolicy
