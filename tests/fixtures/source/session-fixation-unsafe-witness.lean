namespace SourceSessionFixationUnsafe
open CWE.SessionIdentifierProtocol

def associate (environment : Environment) (state : CWE.SessionIdentifierProtocol.State) (request : Association) : CWE.SessionIdentifierProtocol.State :=
  CWE.SessionIdentifierProtocol.associate environment state request

def complete (environment : Environment) (state : CWE.SessionIdentifierProtocol.State) (request : Creation) : CWE.SessionIdentifierProtocol.State :=
  CWE.SessionIdentifierProtocol.reuse environment state request

def serve (environment : Environment) (state : CWE.SessionIdentifierProtocol.State) (request : Use) : CWE.SessionIdentifierProtocol.State :=
  CWE.SessionIdentifierProtocol.serve environment state request

end SourceSessionFixationUnsafe
