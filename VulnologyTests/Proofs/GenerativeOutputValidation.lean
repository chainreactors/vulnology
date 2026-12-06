import Vulnology.CWE.GenerativeOutputValidation

namespace VulnologyTests.Proofs.GenerativeOutputValidation

theorem case_1426_observed_omission : (
open CWE CWE.GenerativeOutputBoundary in ImproperValidationOfGenerativeOutput (Assessment.mk true true none true false).model ()
) :=
(CWE.GenerativeOutputBoundary.Assessment.finding_iff _).mpr (by decide)

theorem case_1426_improper_admission : (
open CWE CWE.GenerativeOutputBoundary in ImproperValidationOfGenerativeOutput (Assessment.mk true true (some true) false true).model ()
) :=
(CWE.GenerativeOutputBoundary.Assessment.finding_iff _).mpr (by decide)

theorem case_1426_continued_use : (
open CWE CWE.GenerativeOutputBoundary in ImproperValidationOfGenerativeOutput (Assessment.mk true true (some false) false true).model ()
) :=
(CWE.GenerativeOutputBoundary.Assessment.finding_iff _).mpr (by decide)

theorem case_1426_withheld : (
open CWE CWE.GenerativeOutputBoundary in ¬ ImproperValidationOfGenerativeOutput (Assessment.mk true true (some false) false false).model ()
) :=
(not_congr (CWE.GenerativeOutputBoundary.Assessment.finding_iff _)).mpr (by decide)

theorem case_1426_conservative_rejection : (
open CWE CWE.GenerativeOutputBoundary in ¬ ImproperValidationOfGenerativeOutput (Assessment.mk true true (some false) true false).model ()
) :=
(not_congr (CWE.GenerativeOutputBoundary.Assessment.finding_iff _)).mpr (by decide)

theorem case_1426_incomplete_observation : (
open CWE CWE.GenerativeOutputBoundary in ¬ ImproperValidationOfGenerativeOutput (Assessment.mk true false none false true).model ()
) :=
(not_congr (CWE.GenerativeOutputBoundary.Assessment.finding_iff _)).mpr (by decide)

theorem case_1426_controlled_generator : (
open CWE CWE.GenerativeOutputBoundary in ¬ ImproperValidationOfGenerativeOutput (Assessment.mk false true none false true).model ()
) :=
(not_congr (CWE.GenerativeOutputBoundary.Assessment.finding_iff _)).mpr (by decide)

theorem case_1426_to_707 : (
open CWE CWE.GenerativeOutputBoundary in ∀ {C G V P T : Type} {m : GenerativeOutputBoundary C G V P} {c : C} (flow : MessageFlow C V T), ImproperValidationOfGenerativeOutput m c → flow.inScope c → (∀ g v p, m.Occurrence c g v p → flow.produced c v) → (∀ g v p, m.Occurrence c g v p → ∃ result, flow.interpret v result ∧ ¬ flow.SafeResult c result) → ImproperNeutralization flow c
) :=
CWE.GenerativeOutputBoundary.to_707

theorem case_1426_benign_interpretation : (
open CWE CWE.GenerativeOutputBoundary in ImproperValidationOfGenerativeOutput (Assessment.mk true true none true true).model () ∧ ¬ ImproperNeutralization benignConsumer ()
) :=
CWE.GenerativeOutputBoundary.missing_without_707

end VulnologyTests.Proofs.GenerativeOutputValidation
