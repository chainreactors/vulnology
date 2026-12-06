namespace SourceUrlDecodingUnsafeAsOnce
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := twice
def run (sources : Option (List Source)) : Execution :=
  CWE.UrlDecodingRuntime.run program sources
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  CWE.UrlDecodingRuntime.execute run occurrence sources history
end SourceUrlDecodingUnsafeAsOnce
