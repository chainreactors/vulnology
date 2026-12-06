namespace SourceSecurityRecording
open CWE.SecurityRecordingRuntime

def safe : Operation := CWE.SecurityRecordingRuntime.evaluate (faithful)

def silent : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with channel := .suppress })

def alternate : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with names := .supplied })

def incomplete : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with source := false })

def noisy : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with copies := .triple })

def leaky : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with secret := true })

def displayOnly : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with channel := .display })

def recordOnly : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with channel := .log })

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  { CWE.SecurityRecordingRuntime.run operation available requests state with
    logs := [], pending := [], failure := none, trace := [] }

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.SecurityRecordingRuntime.execute operation available request state history

end SourceSecurityRecording
