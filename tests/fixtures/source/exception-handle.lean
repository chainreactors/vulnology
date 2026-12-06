namespace SourceException

def handle (error : CWE.ExceptionExamples.Error) : Option (Option CWE.ExceptionExamples.Response) :=
  some (some (CWE.ExceptionExamples.safeResponse error))

end SourceException
