namespace SourcePrivilegeContext

def switch (request : CWE.PrivilegeContextExamples.Request) (_ : CWE.PrivilegeContextExamples.Stage) : List Nat :=
  request.sourceRights

end SourcePrivilegeContext
