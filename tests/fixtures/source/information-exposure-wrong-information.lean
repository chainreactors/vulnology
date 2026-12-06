namespace SourceInformationExposure

open CWE.InformationExposureRuntime

def program : Program := ⟨.append (.literal 0) (.field 2), false⟩

def evaluate (request : Request) : Evaluation :=
  CWE.InformationExposureRuntime.evaluate program request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.InformationExposureRuntime.execute evaluate request history

end SourceInformationExposure
