import Vulnology.CWE.SingletonSynchronization

namespace VulnologyTests.Proofs.SingletonSynchronization

theorem case_543_to_820 : (
open CWE SingletonCreation in ∀ {S E P R A : Type} (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A) (i : S) (r : R), UnsynchronizedSingletonCreation m → p.inScope r → p.shared r → p.requiresCoordination r → PathWithoutAttempt m p i r → MissingSynchronization p i
) :=
by
  intro S E P R A m p i r h scope shared needed path
  exact CWE.SingletonCreation.missing_parent h.2.2 scope shared needed path

theorem case_543_to_662 : (
open CWE SingletonCreation in ∀ {S E P R A : Type} (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A) (i : S) (r : R), UnsynchronizedSingletonCreation m → p.inScope r → p.shared r → p.requiresExclusive r → PathConflict m p i r → ImproperSynchronization p i
) :=
by
  intro S E P R A m p i r h scope shared needed path
  exact CWE.SingletonCreation.exclusive_parent scope shared needed (h.2.2.conflict path)

theorem case_1096_to_820 : (
open CWE SingletonCreation in ∀ {S E P R A : Type} (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A) (i : S) (r : R), ImproperSingletonClassCreation m i → p.inScope r → p.shared r → p.requiresCoordination r → PathWithoutAttempt m p i r → (¬ m.Omission → ¬ m.Repeated i) → MissingSynchronization p i
) :=
by
  intro S E P R A m p i r h scope shared needed path enough
  exact CWE.SingletonCreation.missing_parent (h.2.2.omission enough) scope shared needed path

theorem case_1096_to_662 : (
open CWE SingletonCreation in ∀ {S E P R A : Type} (m : SingletonCreation S E P) (p : SynchronizationProtocol S E R A) (i : S) (r : R), ImproperSingletonClassCreation m i → p.inScope r → p.shared r → p.requiresExclusive r → PathConflict m p i r → RepeatConflict m p i r → ImproperSynchronization p i
) :=
by
  intro S E P R A m p i r h scope shared needed path repeated
  exact CWE.SingletonCreation.exclusive_parent scope shared needed (h.2.2.conflict path repeated)

end VulnologyTests.Proofs.SingletonSynchronization
