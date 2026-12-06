namespace SourceActorWorkflow
open CWE.ActorWorkflowRuntime

def safe : Operation := fun _ request state =>
  match state.failure with
  | some _ => state
  | none => reject request state .inactive

def wrongSequence : Operation := CWE.ActorWorkflowRuntime.step { strict with sequence := false }

def omitted : Operation := CWE.ActorWorkflowRuntime.step { strict with completion := false }

def interrupted : Operation := CWE.ActorWorkflowRuntime.step { strict with interruption := false }

def late : Operation := CWE.ActorWorkflowRuntime.step { strict with timeframe := false }

def evaluate (operation : Operation) (available : Option Environment) (requests : List Request) (state : Machine) : Machine :=
  CWE.ActorWorkflowRuntime.run operation available requests state

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ActorWorkflowRuntime.execute operation available request state history

end SourceActorWorkflow
