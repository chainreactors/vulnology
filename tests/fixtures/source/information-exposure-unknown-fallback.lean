namespace SourceInformationExposure

open CWE.InformationExposureRuntime

def program : Program := ⟨.append (.literal 0) (.field 1), false⟩

def evaluate (request : Request) : Evaluation :=
  match CWE.InformationExposureRuntime.evaluate program request with
  | .error _ => .done ⟨[], none, [], none, .message⟩ ⟨.message [], request.logHistory, [], none, .notRequested⟩
  | result@(.done _ _) => result

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.InformationExposureRuntime.execute evaluate request history

end SourceInformationExposure
