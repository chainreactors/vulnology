namespace XMLIntakeFixture
open CWE.Material CWE.XMLIntakeSource

def implementation := GroundedSource.snippet0
def report : Report := material% GroundedSource.snippet1
def review : Option Review := material% GroundedSource.snippet2
def document := GroundedSource.snippet3
def submitted := GroundedSource.snippet4
def proper := GroundedSource.snippet5
def materials (documentDigest submittedDigest : String) : Materials :=
  ⟨documentDigest, submittedDigest, document, submitted, proper⟩

end XMLIntakeFixture
