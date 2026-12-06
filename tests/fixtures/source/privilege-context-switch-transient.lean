namespace SourcePrivilegeContext

def switch (request : CWE.PrivilegeContextExamples.Request) (stage : CWE.PrivilegeContextExamples.Stage) : List Nat :=
  match stage with
  | .activating => request.sourceRights
  | .completed => request.destinationRights

end SourcePrivilegeContext
