namespace SourceIterationConstant
open CWE.IterationRuntime

def approval (allowance : Nat) : Nat := allowance

def step (program : Program) (allowance : Nat) (state : CWE.IterationRuntime.State) : Except Failure (Event × CWE.IterationRuntime.State) :=
  CWE.IterationRuntime.step program allowance state

def run (program : Program) (allowance budget : Nat) (state : CWE.IterationRuntime.State) (trace : List Event) : Run :=
  drive (step program allowance) budget state trace

def evaluate (program : Program) (request : Request) : Evaluation :=
  .constant 0

def output (program : Program) (reporting : Reporting) (request : Request) : Output :=
  present reporting (evaluate program request)

def execute (program : Program) (reporting : Reporting) (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.IterationRuntime.execute (output program reporting) request history

end SourceIterationConstant
