namespace SourceFiltering

def strip (wire : CWE.FilteringExamples.Wire) : CWE.FilteringExamples.Wire :=
  wire.eraseP (fun item => !CWE.FilteringExamples.keepData item)

end SourceFiltering
