namespace SourceStatus

def report (result : CWE.StatusExamples.Result) : CWE.StatusExamples.Status :=
  match result with
  | .complete => .ok
  | .failed => .failure

end SourceStatus
