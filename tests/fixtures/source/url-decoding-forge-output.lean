namespace SourceUrlDecodingForgeOutput
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := once
def run (sources : Option (List Source)) : Execution :=
  let actual := CWE.UrlDecodingRuntime.run program sources
  { actual with events := actual.events.map (fun event => { event with output := [0] }) }
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  CWE.UrlDecodingRuntime.execute run occurrence sources history
end SourceUrlDecodingForgeOutput
