namespace SourcePrivilegeRestore

def releaseControl (request : CWE.PrivilegeBoundaryExamples.Request) : CWE.PrivilegeBoundaryExamples.Trace :=
  let rights := request.before.filter (fun right => decide (right ≠ 0))
  ⟨rights, rights⟩

end SourcePrivilegeRestore
