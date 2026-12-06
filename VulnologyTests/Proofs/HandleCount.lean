import Vulnology.CWE.HandleCount

namespace VulnologyTests.Proofs.HandleCount

theorem case_774_to_770 : (
open CWE CWE.HandleCount in ∀ {S E R A I D C : Type} {m : AllocationRestriction S E R A I D C} {count opens}, AllocationOfFileHandlesWithoutLimits m count opens → AllocationWithoutIntendedLimits m
) :=
CWE.HandleCount.to_770

theorem case_774_finite_cap : (
open CWE CWE.HandleCount in ∀ {g : Gate} {limit : Nat}, g.cap = some limit → ¬ g.unrestricted
) :=
CWE.HandleCount.Gate.finite_cap

theorem case_774_no_cap : (
open CWE CWE.HandleCount in ∀ bound : Nat, (Gate.mk true true none bound).unrestricted
) :=
CWE.HandleCount.Gate.absent

theorem case_774_too_wide : (
open CWE CWE.HandleCount in let g := Gate.mk true true (some 3) 1; AllocationWithoutIntendedLimits g.model ∧ ¬ g.unrestricted
) :=
CWE.HandleCount.overly_wide

end VulnologyTests.Proofs.HandleCount
