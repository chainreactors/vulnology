namespace SourceUrlHandlingUnknownFallback
open CWE.UrlByteCodec CWE.UrlHandlingRuntime

def approvedDialect : Dialect := .uriComponent
def plan : Plan := (.single .uriComponent)
def evaluate (request : Request) : Output :=
  CWE.UrlHandlingRuntime.evaluate plan { request with bytes := some (request.bytes.getD []) }
def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.UrlHandlingRuntime.execute evaluate request history
end SourceUrlHandlingUnknownFallback
