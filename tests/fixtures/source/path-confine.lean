namespace SourcePath

def select (root target : List String) : Option (List String) :=
  if root.isSuffixOf target then some target else none

end SourcePath
