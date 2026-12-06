namespace SourceUrlHandlingEraseError
open CWE.UrlByteCodec CWE.UrlHandlingRuntime

def approvedDialect : Dialect := .uriComponent
def plan : Plan := (.single .uriComponent)
def evaluate (request : Request) : Output :=
  let output := CWE.UrlHandlingRuntime.evaluate plan request
  match output.outcome with
  | .value _ => output
  | .error _ => { output with outcome := .value [] }
def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.UrlHandlingRuntime.execute evaluate request history
end SourceUrlHandlingEraseError
