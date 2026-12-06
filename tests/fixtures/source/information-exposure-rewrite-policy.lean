namespace SourceInformationExposure

open CWE.InformationExposureRuntime

def program : Program := ⟨.append (.literal 0) (.field 1), false⟩

def evaluate (request : Request) : Evaluation :=
  CWE.InformationExposureRuntime.evaluate program { request with sensitivity := request.sensitivity.map (List.map (fun entry => (entry.1, false))) }

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.InformationExposureRuntime.execute evaluate request history

end SourceInformationExposure
