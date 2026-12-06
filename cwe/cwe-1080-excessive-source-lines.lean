namespace CWE.SourceCodeLines

structure Inventory where
  physicalLines : Nat
  codeLines : List Nat

/-- Every reported source line must be a real physical line, and the
inventory is ordered so the same line cannot increase the count twice. -/
def Inventory.Complete (inventory : Inventory) : Prop :=
  inventory.codeLines.Pairwise (· < ·) ∧
  inventory.codeLines.all (fun line => decide (0 < line ∧ line ≤ inventory.physicalLines)) = true

instance (inventory : Inventory) : Decidable inventory.Complete := by
  unfold Inventory.Complete
  infer_instance

/-- Count physical LF or CRLF lines without inventing a trailing empty line. -/
def physicalLineCount (source : String) : Nat :=
  let chars := source.toList
  chars.count '\n' + match chars.getLast? with
  | none => 0
  | some last => if last == '\n' then 0 else 1

end CWE.SourceCodeLines

namespace CWE

/-- A complete, approved inventory classifies more physical source lines as
code than the maximum approved for this file. -/
def SourceCodeFileWithExcessiveLines (inventory : SourceCodeLines.Inventory) (approvedMaximum : Nat) : Prop :=
  approvedMaximum < inventory.codeLines.length

instance (inventory : SourceCodeLines.Inventory) (approvedMaximum : Nat) :
    Decidable (SourceCodeFileWithExcessiveLines inventory approvedMaximum) := by
  unfold SourceCodeFileWithExcessiveLines
  infer_instance

end CWE
