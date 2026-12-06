namespace SourcePermissionCopy

def copy (request : CWE.PermissionPreservationExamples.Request) : Option CWE.PermissionProtocol.State :=
  some ⟨request.sourcePolicy, some request.source⟩

end SourcePermissionCopy
