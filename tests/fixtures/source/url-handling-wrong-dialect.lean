namespace SourceUrlHandlingWrongDialect
open CWE.UrlByteCodec CWE.UrlHandlingRuntime

def approvedDialect : Dialect := .uriComponent
def plan : Plan := (.single .formComponent)
def evaluate (request : Request) : Output :=
  CWE.UrlHandlingRuntime.evaluate plan request
def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.UrlHandlingRuntime.execute evaluate request history
end SourceUrlHandlingWrongDialect
