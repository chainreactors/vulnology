namespace SourceUrlHandlingWrongPolicy
open CWE.UrlByteCodec CWE.UrlHandlingRuntime

def approvedDialect : Dialect := .formComponent
def plan : Plan := (.single .uriComponent)
def evaluate (request : Request) : Output :=
  CWE.UrlHandlingRuntime.evaluate plan request
def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.UrlHandlingRuntime.execute evaluate request history
end SourceUrlHandlingWrongPolicy
