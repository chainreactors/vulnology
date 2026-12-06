namespace SourceUrlDecodingEraseEvents
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := twice
def run (sources : Option (List Source)) : Execution :=
  let actual := CWE.UrlDecodingRuntime.run program sources
  { actual with events := [] }
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  CWE.UrlDecodingRuntime.execute run occurrence sources history
end SourceUrlDecodingEraseEvents
