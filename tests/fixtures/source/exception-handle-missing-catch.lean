namespace SourceException

def handle (error : CWE.ExceptionExamples.Error) : Option (Option CWE.ExceptionExamples.Response) :=
  if error = .denied then some (some .stop) else none

end SourceException
