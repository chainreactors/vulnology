namespace SourceUrlDecodingWrongScheme
open CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples

def program : List Command := [⟨.original 0, 0, some .formComponent⟩]
def run (sources : Option (List Source)) : Execution :=
  CWE.UrlDecodingRuntime.run program sources
def execute (occurrence : Nat) (sources : Option (List Source)) (history : List Audit) : Execution × List Audit :=
  CWE.UrlDecodingRuntime.execute run occurrence sources history
end SourceUrlDecodingWrongScheme
