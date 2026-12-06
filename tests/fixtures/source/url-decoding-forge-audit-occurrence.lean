namespace SourceUrlDecodingForgeAuditOccurrence
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := once
def run (sources : Option (List Source)) : Execution :=
  CWE.UrlDecodingRuntime.run program sources
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  CWE.UrlDecodingRuntime.execute run 0 sources history
end SourceUrlDecodingForgeAuditOccurrence
