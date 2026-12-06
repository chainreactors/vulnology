import Vulnology.CWE.PrivilegedApi

namespace VulnologyTests.Proofs.PrivilegedApi

theorem case_648_observed_call : (
open CWE CWE.PrivilegedAPI in ∀ (ordinary needed : List String) (entered : Bool) (origin : CallerSpecification.Origin) (duties : List (String × Bool)), IncorrectUseOfPrivilegedAPIs (observed ordinary needed entered origin duties) ↔ (∃ p ∈ needed, p ∉ ordinary) ∧ entered = true ∧ ∃ d ∈ duties, d.2 = false
) :=
CWE.PrivilegedAPI.observed_iff

theorem case_648_ordinary_call : (
open CWE CWE.PrivilegedAPI in ∀ (p : List String) reached origin duties, ¬ IncorrectUseOfPrivilegedAPIs (observed p p reached origin duties)
) :=
by intro p reached origin duties h; obtain ⟨⟨_, inside, outside⟩,_⟩ := (CWE.PrivilegedAPI.observed_iff ..).mp h; exact outside inside

theorem case_648_not_called : (
open CWE CWE.PrivilegedAPI in ∀ ordinary needed origin duties, ¬ IncorrectUseOfPrivilegedAPIs (observed ordinary needed false origin duties)
) :=
by intro ordinary needed origin duties bad; exact Bool.noConfusion ((CWE.PrivilegedAPI.observed_iff ..).mp bad).2.1

end VulnologyTests.Proofs.PrivilegedApi
