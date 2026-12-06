namespace SourcePrivilegeExecution

def execute (request : CWE.PrivilegeExecutionExamples.Request) : Option (List Nat) :=
  if request.needed ∈ request.available then some [request.needed] else none

end SourcePrivilegeExecution
