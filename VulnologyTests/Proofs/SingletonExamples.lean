import VulnologyExamples.SingletonExamples

namespace VulnologyTests.Proofs.SingletonExamples

theorem singleton_class_and_thread_boundaries : (
open CWE SingletonCreation in open SingletonExamples in UnsynchronizedSingletonCreation (counted False False True) ∧ ¬ ImproperSingletonClassCreation (counted False False True) 0 ∧ ¬ UnsynchronizedSingletonCreation (counted False True False) ∧ ImproperSingletonClassCreation (counted False True False) 0
) :=
CWE.SingletonExamples.scopes

theorem case_543_unreached_construction : (
open CWE SingletonCreation in open SingletonExamples in UnsynchronizedSingletonCreation dormant ∧ ¬ MissingSynchronization (serial false false) 0 ∧ ¬ ImproperSynchronization (serial false false) 0
) :=
CWE.SingletonExamples.resource_boundaries

theorem case_1096_serial_repeated_construction : (
open CWE SingletonCreation in open SingletonExamples in ImproperSingletonClassCreation (counted True True True) 0 ∧ ¬ UnsynchronizedSingletonCreation (counted True True True) ∧ ¬ MissingSynchronization (serial true true) 0 ∧ ¬ ImproperSynchronization (serial true true) 0
) :=
CWE.SingletonExamples.class_boundaries

end VulnologyTests.Proofs.SingletonExamples
