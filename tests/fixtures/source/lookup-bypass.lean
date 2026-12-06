namespace SourceLookup

/-- A source mutation that omits the ACL check. The safe-source refinement
certificate cannot be reused for this implementation. -/
def read (_grants : Nat → Nat → Bool) (_actor key : Nat) : Option Nat :=
  some key

end SourceLookup
