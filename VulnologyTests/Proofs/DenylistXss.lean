import Vulnology.CWE.DenylistXss

namespace VulnologyTests.Proofs.DenylistXss

theorem case_692_omitted_active : (
open CWE CWE.DenylistXSS in active.finding
) :=
by decide

theorem case_692_escaped_output : (
open CWE CWE.DenylistXSS in IncompleteDenylist escaped.chain.list () ∧ ¬ escaped.finding
) :=
CWE.DenylistXSS.escaped_boundary

theorem case_692_listed_input : (
open CWE CWE.DenylistXSS in ¬ ({ active with listed := true } : Sample).finding
) :=
by decide

theorem case_692_allowlist : (
open CWE CWE.DenylistXSS in ¬ ({ active with deny := false } : Sample).finding
) :=
by decide

theorem case_692_refused_input : (
open CWE CWE.DenylistXSS in ¬ ({ active with accepted := false } : Sample).finding
) :=
by decide

theorem case_692_safe_input : (
open CWE CWE.DenylistXSS in ¬ ({ active with safe := true } : Sample).finding
) :=
by decide

theorem case_692_other_protection : (
open CWE CWE.DenylistXSS in ¬ ({ active with defends := false } : Sample).finding
) :=
by decide

theorem case_692_unrelied_list : (
open CWE CWE.DenylistXSS in ¬ ({ active with relies := false } : Sample).finding
) :=
by decide

theorem case_692_own_page : (
open CWE CWE.DenylistXSS in ¬ ({ active with caption := { active.caption with reader := "writer" } } : Sample).finding
) :=
by decide

theorem case_692_to_184 : (
open CWE CWE.DenylistXSS in ∀ {I K W M U : Type} {c : Chain I K W M U} {i : I}, IncompleteDenylistToCrossSiteScripting c i → IncompleteDenylist c.list i
) :=
CWE.DenylistXSS.to_184

theorem case_692_to_79 : (
open CWE CWE.DenylistXSS in ∀ {I K W M U : Type} {c : Chain I K W M U} {i : I}, IncompleteDenylistToCrossSiteScripting c i → ImproperNeutralizationDuringWebPageGeneration c.page i
) :=
CWE.DenylistXSS.to_79

theorem case_692_accepted_unsafe : (
open CWE CWE.DenylistXSS in ∀ {I K W M U : Type} {c : Chain I K W M U} {i : I}, IncompleteDenylistToCrossSiteScripting c i → ImproperInputValidation c.list.validation i
) :=
CWE.DenylistXSS.accepted_unsafe

theorem case_692_active_validation : (
open CWE CWE.DenylistXSS in active.finding ∧ ImproperInputValidation active.chain.list.validation ()
) :=
CWE.DenylistXSS.active_chain

end VulnologyTests.Proofs.DenylistXss
