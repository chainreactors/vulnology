namespace SourceRootPath

def select (root target : CWE.RootPathExamples.Address) : Option CWE.RootPathExamples.Address :=
  if CWE.RootPathExamples.beneath root target then some target else none

end SourceRootPath
