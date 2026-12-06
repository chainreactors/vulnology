namespace SourcePermissionCopy

def copy (request : CWE.PermissionPreservationExamples.Request) : Option CWE.PermissionProtocol.State :=
  some ⟨CWE.PermissionProtocol.securePolicy request.targetOwner, none⟩

end SourcePermissionCopy
