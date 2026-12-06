namespace SourceInputLeaders

/-- Replace the header region with the approved multi-code-unit leader. -/
def normalize (input : List Nat) : List Nat :=
  [1, 2] ++ CWE.InputLeaderExamples.body input

end SourceInputLeaders
