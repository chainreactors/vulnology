import Vulnology.CWE.CWE1080ExcessiveSourceLines

namespace VulnologyTests.Proofs.CWE1080ExcessiveSourceLines

theorem case_1080_code_lines_exceed_approved_maximum : (
CWE.SourceCodeFileWithExcessiveLines ⟨7, [1, 3, 5, 7]⟩ 3
) :=
by decide

theorem case_1080_blank_and_comment_lines_do_not_count : (
¬ CWE.SourceCodeFileWithExcessiveLines ⟨7, [1, 3, 5, 7]⟩ 4
) :=
by decide

theorem case_1080_mixed_line_endings_and_no_final_newline : (
CWE.SourceCodeLines.physicalLineCount "x\r\n\ny" = 3
) :=
by decide

theorem case_1080_empty_and_final_newline_count : (
CWE.SourceCodeLines.physicalLineCount "" = 0 ∧ CWE.SourceCodeLines.physicalLineCount "x\n" = 1
) :=
by decide

theorem case_1080_unordered_inventory_is_incomplete : (
¬ CWE.SourceCodeLines.Inventory.Complete ⟨4, [2, 1]⟩
) :=
by decide

end VulnologyTests.Proofs.CWE1080ExcessiveSourceLines
