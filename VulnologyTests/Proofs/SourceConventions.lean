import Vulnology.Mod.SourceConventions

namespace VulnologyTests.Proofs.SourceConventions

theorem case_1114_to_1078_style_rule : (
open CWE in ∀ {A S E : Type} (a : Conventions.Assessment A S E), InappropriateWhitespaceStyle a → InappropriateSourceCodeStyle a
) :=
fun _ violation => CWE.Conventions.Assessment.styleViolation_implies_sourceStyle violation

theorem case_1115_to_1078_style_rule : (
open CWE in ∀ {A S E : Type} (a : Conventions.Assessment A S E), SourceElementMissingStandardPrologue a → InappropriateSourceCodeStyle a
) :=
fun _ violation => CWE.Conventions.Assessment.styleViolation_implies_sourceStyle violation

theorem case_1078_style_to_convention : (
open CWE in ∀ {A S E : Type} (a : Conventions.Assessment A S E), InappropriateSourceCodeStyle a → InsufficientAdherenceToConventions a
) :=
fun _ => CWE.sourceStyle_implies_convention

end VulnologyTests.Proofs.SourceConventions
