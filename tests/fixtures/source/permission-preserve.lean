namespace SourcePermissionCopy

def copy (request : CWE.PermissionPreservationExamples.Request) : Option CWE.PermissionProtocol.State :=
  some ⟨request.sourcePolicy.remap request.targetOwner, some request.source⟩

end SourcePermissionCopy
