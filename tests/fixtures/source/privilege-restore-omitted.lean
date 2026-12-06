namespace SourcePrivilegeRestore

def releaseControl (request : CWE.PrivilegeBoundaryExamples.Request) : CWE.PrivilegeBoundaryExamples.Trace :=
  let rights := request.before
  ⟨rights, rights⟩

end SourcePrivilegeRestore
