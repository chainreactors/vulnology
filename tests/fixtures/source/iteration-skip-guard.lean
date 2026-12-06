namespace SourceIterationSkipGuard
open CWE.IterationRuntime

def approval (allowance : Nat) : Nat := allowance

def step (program : Program) (allowance : Nat) (state : CWE.IterationRuntime.State) : Except Failure (Event × CWE.IterationRuntime.State) :=
  CWE.IterationRuntime.step (match program with | .recursion .checked => .recursion .decreasing | _ => program) allowance state

def run (program : Program) (allowance budget : Nat) (state : CWE.IterationRuntime.State) (trace : List Event) : Run :=
  drive (step program allowance) budget state trace

def evaluate (program : Program) (request : Request) : Evaluation :=
  match request.input, request.allowance, request.budget with
  | none, _, _ => .invalid .missingInput
  | _, none, _ => .invalid .missingAllowance
  | _, _, none => .invalid .missingBudget
  | some input, some allowance, some budget =>
      match program with
      | .constant value => .constant value
      | _ => .ran (run program (approval allowance) budget (initial program input) [])

def output (program : Program) (reporting : Reporting) (request : Request) : Output :=
  present reporting (evaluate program request)

def execute (program : Program) (reporting : Reporting) (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.IterationRuntime.execute (output program reporting) request history

end SourceIterationSkipGuard
