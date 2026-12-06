namespace SourceSessionFixation
open CWE.SessionIdentifierProtocol

def associate (environment : Environment) (state : CWE.SessionIdentifierProtocol.State) (request : Association) : CWE.SessionIdentifierProtocol.State :=
  CWE.SessionIdentifierProtocol.associate environment state request

def complete (environment : Environment) (state : CWE.SessionIdentifierProtocol.State) (request : Creation) : CWE.SessionIdentifierProtocol.State :=
  let result := CWE.SessionIdentifierProtocol.complete environment state request
  { result with aliases := result.aliases ++ state.aliases.filter (fun alias => alias.session == request.login.session) }

def serve (environment : Environment) (state : CWE.SessionIdentifierProtocol.State) (request : Use) : CWE.SessionIdentifierProtocol.State :=
  CWE.SessionIdentifierProtocol.serve environment state request

end SourceSessionFixation
