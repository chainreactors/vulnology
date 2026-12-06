namespace BehavioralChangeFixture

open CWE.Material CWE.BehavioralChange.Source

def beforeSource : String := GroundedSource.snippet0
def beforeReport : ConstantReturnSource.Report := material% GroundedSource.snippet1
def afterSource : String := GroundedSource.snippet2
def afterReport : ConstantReturnSource.Report := material% GroundedSource.snippet3
def receipt : Receipt := material% GroundedSource.snippet4
def input (component partner : String) (before after : Deployment) : Input :=
  ⟨component, partner, ⟨before, beforeSource, beforeReport⟩, ⟨after, afterSource, afterReport⟩⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) := [⟨3, .error .unknownReceipt⟩]

end BehavioralChangeFixture
