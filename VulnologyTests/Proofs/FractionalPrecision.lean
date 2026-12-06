import Vulnology.CWE.FractionalPrecision

namespace VulnologyTests.Proofs.FractionalPrecision

theorem case_1339_sensitive_consumption : (
open CWE in ∀ {Q N F R : Type} {m : FractionalProcessing Q N F R} {q : Q}, InsufficientRealNumberPrecision m q → (∀ n, m.represented q n → m.calculation.produced q (m.process q n) → ¬ m.calculation.correct q (m.process q n) → ∃ use, m.calculation.consumed q (m.process q n) use) → IncorrectCalculation m.calculation q
) :=
@CWE.fractional_precision_implies_682

theorem case_1339_without_later_use : (
open CWE in ∃ m : FractionalProcessing Unit Bool Bool Bool, InsufficientRealNumberPrecision m () ∧ ¬ IncorrectCalculation m.calculation ()
) :=
CWE.unused_fractional_error

theorem case_1339_preserved_result : (
open CWE in ∀ {Q N F R : Type} {m : FractionalProcessing Q N F R} {q : Q}, (∀ n, m.represented q n → m.calculation.correct q (m.process q n)) → ¬ InsufficientRealNumberPrecision m q
) :=
@CWE.surviving_precision_excludes_1339

end VulnologyTests.Proofs.FractionalPrecision
