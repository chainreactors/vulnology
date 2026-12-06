namespace SourceBlockControlChangedIntent

open CWE.BlockControlProtocol

def environment : Environment := single

def program : Program := missing

def reporting : Reporting := .exact

def parsed : Except Failure Parsed := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BlockControlProtocol.evaluate program request

def run (request : Request) : Output :=
  CWE.BlockControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BlockControlProtocol.execute run request history

end SourceBlockControlChangedIntent
