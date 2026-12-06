import Vulnology.CWE.ObjectHash

namespace VulnologyTests.Proofs.ObjectHash

theorem case_581_lawful_hashable : (
∀ {A : Type} [BEq A] [Hashable A], (∀ a b : A, ¬ CWE.InconsistentObjectHash (· == ·) hash a b) ↔ LawfulHashable A
) :=
@CWE.ObjectHash.consistent_iff_lawful

theorem case_581_hash_collision : (
∀ {A H : Type} (eqv : A → A → Bool) (code : A → H) (a b), code a = code b → ¬ CWE.InconsistentObjectHash eqv code a b
) :=
by intro A H eqv code a b same; exact CWE.ObjectHash.collision_excludes same

end VulnologyTests.Proofs.ObjectHash
