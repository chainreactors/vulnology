namespace SourceResourceClearingPartialClear

open CWE CWE.ResourceClearingRuntime

def perform (program : Program) (policy : Policy) (command : Command) : Action Unit :=
  CWE.ResourceClearingRuntime.perform {program with clear := .firstCells 1} policy command

def dispatch (program : Program) (policy : Policy) (state : CWE.ResourceClearingRuntime.State) (command : Command) : CWE.ResourceClearingRuntime.State × Option Failure :=
  match perform program policy command state.toMachine with
  | .ok _ actual => (⟨actual,state.errors⟩,none)
  | .error reason retained => (failure ⟨retained,state.errors⟩ reason,some reason)

def drive (program : Program) (policy : Policy) (state : CWE.ResourceClearingRuntime.State)
    (commands : List Command) : CWE.ResourceClearingRuntime.State × Option Failure :=
  driveWith (dispatch program policy) state commands

def evaluate (program : Program) (request : Request) : Evaluation :=
  match CheckedInput.require Failure.unknownPolicy request.policy,
      CheckedInput.require Failure.unknownCommands request.commands with
  | .error reason, _ | _, .error reason => ⟨failure initial reason,some reason⟩
  | .ok policy, .ok commands =>
      let actual := drive program policy initial commands
      ⟨actual.1,actual.2⟩

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    Evaluation × List Audit :=
  let actual := operation request
  (actual,history ++ [⟨request.occurrence,actual⟩])

end SourceResourceClearingPartialClear
