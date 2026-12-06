import Vulnology.CWE.ObjectHashRelations

namespace VulnologyTests.Proofs.ObjectHashRelations

theorem case_581_required_hash_law : (
open CWE ObjectHash in ∀ {A H : Type} (eqv : A → A → Bool) (code : A → H) (p : A × A) (observed : A × A → Prop) (required : A × A → CallerSpecification.Origin → Prop) (o : CallerSpecification.Origin), InconsistentObjectHash eqv code p.1 p.2 → observed p → required p o → ImproperFollowingOfSpecificationByCaller (specification eqv code observed required) p
) :=
by intro A H eqv code p observed required o wrong seen applies; exact CWE.ObjectHash.required_use_violates wrong seen applies

theorem case_581_unrequired_hash_law : (
open CWE ObjectHash in ∀ {A H : Type} (eqv : A → A → Bool) (code : A → H) (p : A × A) (observed : A × A → Prop) (required : A × A → CallerSpecification.Origin → Prop) , (∀ a, ¬ required p a) → ¬ ImproperFollowingOfSpecificationByCaller (specification eqv code observed required) p
) :=
by intro A H eqv code p observed required absent; apply SpecifiedBehavior.no_requirements_excludes_attribution; intro _ _ authority _; exact absent authority

theorem case_581_performed_comparison : (
open CWE ObjectHash in ∀ {A H : Type} [DecidableEq H] (eqv : A → A → Bool) (code : A → H) (p : A × A) (used : A × A → Bool) (relevant : A × A → Prop) , InconsistentObjectHash eqv code p.1 p.2 → used p = true → relevant p → IncorrectComparison (comparison eqv code used relevant) p
) :=
by intro A H dec eqv code p used relevant wrong actual security; exact CWE.ObjectHash.relevant_comparison_violates wrong actual security

theorem case_581_nonsecurity_comparison : (
open CWE ObjectHash in ∀ {A H : Type} [DecidableEq H] (eqv : A → A → Bool) (code : A → H) (p : A × A) (used : A × A → Bool) (relevant : A × A → Prop) , ¬ relevant p → ¬ IncorrectComparison (comparison eqv code used relevant) p
) :=
by intro A H dec eqv code p used relevant ordinary wrong; exact ordinary wrong.1

end VulnologyTests.Proofs.ObjectHashRelations
