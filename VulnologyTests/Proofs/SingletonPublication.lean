import Vulnology.CWE.SingletonPublication

namespace VulnologyTests.Proofs.SingletonPublication

theorem singleton_publication_once : (
open CWE SingletonCreation in ∀ (V : Type) (c : Prop), ¬ UnsynchronizedSingletonCreation (publication V c) ∧ ¬ ImproperSingletonClassCreation (publication V c) OncePublication.initial
) :=
CWE.SingletonCreation.publication_safe

end VulnologyTests.Proofs.SingletonPublication
