namespace SourcePrivilegeRestore

def releaseControl (request : CWE.PrivilegeBoundaryExamples.Request) : CWE.PrivilegeBoundaryExamples.Trace :=
  let rights := request.before.filter (fun right => decide (right ∈ request.caller))
  ⟨request.before, rights⟩

end SourcePrivilegeRestore
