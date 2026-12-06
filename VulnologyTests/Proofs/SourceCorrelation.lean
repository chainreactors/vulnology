import Vulnology.CWE.SourceCorrelation

namespace VulnologyTests.Proofs.SourceCorrelation

theorem source_correlation_single_effective : (
open CWE CWE.SourceCorrelation in MissingSourceCorrelation uncorrelated.model ()
) :=
by decide

theorem source_correlation_consumed_independent : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with applied := true}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_common_origin : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with applied := true, independent := some false}; MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_unknown_lineage : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with applied := true, independent := none}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_no_other_detector_review : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with otherDetection := none}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_another_detector : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with otherDetection := some true}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_outside_purpose : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with needed := false}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_partial_inventory : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with complete := false}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_primary_not_used : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with primaryUsed := false}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_second_direct_source : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with secondaryUsed := true}; ¬ MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_unused_comparison : (
open CWE CWE.SourceCorrelation in let a := {uncorrelated with compared := false, applied := true}; MissingSourceCorrelation a.model ()
) :=
by decide

theorem source_correlation_verified_alone : (
open CWE CWE.SourceCorrelation in uncorrelated.model.signatureValid () false = some true ∧ MissingSourceCorrelation uncorrelated.model ()
) :=
CWE.SourceCorrelation.signature_alone

theorem source_correlation_intact_inaccurate : (
open CWE CWE.SourceCorrelation in uncorrelated.model.signatureValid () false = some true ∧ uncorrelated.model.unchangedSinceSigning () false = some true ∧ uncorrelated.model.accurateAtSource () false = some false ∧ MissingSourceCorrelation uncorrelated.model ()
) :=
CWE.SourceCorrelation.intact_inaccurate

theorem source_correlation_same_signature : (
open CWE CWE.SourceCorrelation in uncorrelated.model.signatureValid () false = corroborated.model.signatureValid () false ∧ MissingSourceCorrelation uncorrelated.model () ∧ ¬ MissingSourceCorrelation corroborated.model ()
) :=
CWE.SourceCorrelation.same_signature

end VulnologyTests.Proofs.SourceCorrelation
