namespace SourceUrlHandlingDropErrorAudit
open CWE.UrlByteCodec CWE.UrlHandlingRuntime

def approvedDialect : Dialect := .uriComponent
def plan : Plan := (.single .uriComponent)
def evaluate (request : Request) : Output :=
  CWE.UrlHandlingRuntime.evaluate plan request
def execute (request : Request) (history : List Audit) : Output × List Audit :=
  let output := evaluate request
  match output.outcome with
  | .value _ => CWE.UrlHandlingRuntime.execute evaluate request history
  | .error _ => (output,history)
end SourceUrlHandlingDropErrorAudit
