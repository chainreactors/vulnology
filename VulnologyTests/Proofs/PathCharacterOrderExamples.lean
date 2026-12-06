import VulnologyExamples.PathCharacterOrderExamples

namespace VulnologyTests.Proofs.PathCharacterOrderExamples

theorem character_order_internal_dot : (
open CWE CWE.PathCharacterOrderExamples in ValidateBeforeFilter dotFilter precheck "protected/se.cret".toList
) :=
CWE.PathCharacterOrderExamples.internal_dot_can_invalidate_precheck

theorem character_order_internal_dots : (
open CWE CWE.PathCharacterOrderExamples in ValidateBeforeFilter dotFilter precheck "protected/se...cret".toList
) :=
CWE.PathCharacterOrderExamples.internal_dots_can_invalidate_precheck

theorem character_order_actual_reduction : (
open CWE CWE.PathCharacterExamples in removeDots "protected/se.cret".toList = "protected/secret".toList ∧ List.Sublist (removeDots "protected/se.cret".toList) "protected/se.cret".toList
) :=
CWE.PathCharacterOrderExamples.internal_dot_actually_reduces

theorem character_order_unsafe_collapse : (
open CWE CWE.PathCharacterOrderExamples in UnsafeDataCollapse dotFilter "protected/se.cret".toList
) :=
CWE.PathCharacterOrderExamples.internal_dot_filter_collapses

theorem character_order_effective_recheck : (
open CWE CWE.PathCharacterOrderExamples in ∀ raw, ¬ ValidateBeforeFilter dotFilter rechecked raw
) :=
CWE.PathCharacterOrderExamples.effective_recheck_excludes_order_defect

theorem character_order_public_safe : (
open CWE CWE.PathCharacterOrderExamples in ¬ ValidateBeforeFilter dotFilter precheck "public/report.txt".toList
) :=
CWE.PathCharacterOrderExamples.safe_filtered_name_is_not_order_defect

end VulnologyTests.Proofs.PathCharacterOrderExamples
