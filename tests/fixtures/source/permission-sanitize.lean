namespace SourcePermissions

def sanitize (request : CWE.PermissionExamples.Request) : Option CWE.PermissionProtocol.State :=
  some ⟨CWE.PermissionProtocol.securePolicy request.desired.owner, none⟩

end SourcePermissions
