namespace SourceUrlHandlingDropHistory
open CWE.UrlByteCodec CWE.UrlHandlingRuntime

def approvedDialect : Dialect := .uriComponent
def plan : Plan := (.single .uriComponent)
def evaluate (request : Request) : Output :=
  CWE.UrlHandlingRuntime.evaluate plan request
def execute (request : Request) (history : List Audit) : Output × List Audit :=
  (evaluate request, [])
end SourceUrlHandlingDropHistory
