namespace SourceBehavioralSummary

open CWE.Material CWE.BehavioralSummary.Source

def file (language revision callable : String) : File := ⟨language, revision, callable, GroundedSource.snippet0⟩
def report : Report := material% GroundedSource.snippet1
def policy : Policy := material% GroundedSource.snippet2

end SourceBehavioralSummary
