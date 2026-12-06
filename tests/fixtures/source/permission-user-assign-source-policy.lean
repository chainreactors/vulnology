namespace SourceRuntimePermissions

def assign (request : CWE.PermissionExamples.Request) : Option CWE.PermissionProtocol.State :=
  some ⟨request.sourcePolicy, none⟩

end SourceRuntimePermissions
