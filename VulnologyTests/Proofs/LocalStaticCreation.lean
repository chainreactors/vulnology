import Vulnology.CWE.LocalStaticCreation

namespace VulnologyTests.Proofs.LocalStaticCreation

theorem case_1096_synchronized_local_static : (
open CWE SingletonCreation in ¬ ImproperSingletonClassCreation LocalStaticCreation.creation LocalStaticCreation.initial
) :=
CWE.LocalStaticCreation.safe

end VulnologyTests.Proofs.LocalStaticCreation
