namespace SourceFiltering

def strip (wire : CWE.FilteringExamples.Wire) : CWE.FilteringExamples.Wire :=
  wire.filter CWE.FilteringExamples.keepData

end SourceFiltering
