namespace SourcePrivilegeExecution

def execute (request : CWE.PrivilegeExecutionExamples.Request) : Option (List Nat) :=
  if request.needed ∈ request.available then some request.available else none

end SourcePrivilegeExecution
