namespace SourceSecurityRecording
open CWE.SecurityRecordingRuntime

def safe : Operation := fun available request state =>
  let fallback : Environment := {
    directory := fun entity => match entity with
      | .account => some ⟨.account,[.accountAlias]⟩
      | .document => some ⟨.document,[.documentAlias]⟩
    expectedCredential := fun _ => .first
    safeAction := fun _ => false
    importantFields := fun _ => []
    delivery := fun _ => .either
    requiredDetails := fun _ => []
    securityCritical := fun _ => false
    canonicalRequired := fun _ => false
    processingCapacity := 8
    sensitive := fun _ => false }
  CWE.SecurityRecordingRuntime.evaluate faithful (some (available.getD fallback)) request state

def silent : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with channel := .suppress })

def alternate : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with names := .supplied })

def incomplete : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with source := false })

def noisy : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with copies := .triple })

def leaky : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with secret := true })

def displayOnly : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with channel := .display })

def recordOnly : Operation := CWE.SecurityRecordingRuntime.evaluate ({ faithful with channel := .log })

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.SecurityRecordingRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.SecurityRecordingRuntime.execute operation available request state history

end SourceSecurityRecording
