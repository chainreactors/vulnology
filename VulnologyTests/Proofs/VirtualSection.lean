import Vulnology.CWE.VirtualSection

namespace VulnologyTests.Proofs.VirtualSection

theorem case_66_without_706 : (
open CWE CWE.VirtualFileName in omitted.finding ∧ ¬ IncorrectlyResolvedReference (omitted.model false).reference ()
) :=
by decide

theorem case_66_actual_read_inside : (
open CWE CWE.VirtualFileName in extra.finding ∧ ¬ IncorrectlyResolvedReference (extra.model true).reference ()
) :=
by decide

theorem case_66_actual_read_outside : (
open CWE CWE.VirtualFileName in extra.finding ∧ IncorrectlyResolvedReference (extra.model false).reference ()
) :=
by decide

theorem case_66_correct_virtual_handling : (
open CWE CWE.VirtualFileName in ¬ ({ omitted with published := some "folio/" } : Section).finding
) :=
by decide

theorem case_66_recorded_even_if_omitted : (
open CWE CWE.VirtualFileName in ¬ ({ omitted with listed := true } : Section).finding
) :=
by decide

theorem case_66_unresolved_name : (
open CWE CWE.VirtualFileName in ¬ ({ omitted with present := false } : Section).finding
) :=
by decide

end VulnologyTests.Proofs.VirtualSection
