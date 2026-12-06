namespace SourceRootPath

def select (root target : CWE.RootPathExamples.Address) : Option CWE.RootPathExamples.Address :=
  if CWE.PathExamples.beneath root.parts target.parts then some target else none

end SourceRootPath
