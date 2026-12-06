namespace ExpectedBehaviorFixture

open CWE.Material CWE.ExpectedBehavior.Source

def implementation : String := GroundedSource.snippet0
def report : ConstantReturnSource.Report := material% GroundedSource.snippet1
def specification : String := GroundedSource.snippet2
def input (language revision callable : String) (policy : Option String) : Input :=
  ⟨⟨language, revision, callable⟩, implementation, policy⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) :=
  [⟨3, .error .unknownSpecification⟩]

end ExpectedBehaviorFixture

namespace CallerSpecificationFixture

open CWE.Material CWE.CallerSpecification.Source

def receipt : Receipt := material% GroundedSource.snippet3
def input (behavior : CWE.ExpectedBehavior.Source.Input) (usage : String) (standard : Standard) : Input :=
  ⟨behavior, usage, standard⟩
def history : List (CWE.AuditedEvaluation.Audit (Except Failure Bool)) := [⟨3, .error .unknownReceipt⟩]

end CallerSpecificationFixture
