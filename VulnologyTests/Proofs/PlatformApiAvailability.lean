import Vulnology.CWE.PlatformApiAvailability

namespace VulnologyTests.Proofs.PlatformApiAvailability

theorem case_589_invoked : (
open CWE CWE.APIAvailability in let e : Assessment := ⟨true,25,[8,25],[(8,false),(25,true)]⟩; CallToNonUbiquitousAPI e.evolution standardAPI ()
) :=
by decide

theorem case_589_uncalled : (
open CWE CWE.APIAvailability in let e : Assessment := ⟨false,25,[8,25],[(8,false),(25,true)]⟩; ¬ CallToNonUbiquitousAPI e.evolution standardAPI ()
) :=
by decide

theorem case_589_unknown_release : (
open CWE CWE.APIAvailability in let e : Assessment := ⟨true,25,[8,25],[(25,true)]⟩; ¬ CallToNonUbiquitousAPI e.evolution standardAPI ()
) :=
by decide

theorem case_589_restricted_targets : (
open CWE CWE.APIAvailability in let e : Assessment := ⟨true,25,[11,25],[(8,false),(11,true),(25,true)]⟩; ¬ CallToNonUbiquitousAPI e.evolution standardAPI ()
) :=
by decide

theorem case_589_to_474 : (
open CWE CWE.APIAvailability in ∀ {R F U E O P D G : Type} {m : FunctionEvolution R F U E O P D} {platform : PlatformAPI F P D G} {r}, CallToNonUbiquitousAPI m platform r → UseOfFunctionWithInconsistentImplementations m r
) :=
CWE.APIAvailability.to_474

end VulnologyTests.Proofs.PlatformApiAvailability
