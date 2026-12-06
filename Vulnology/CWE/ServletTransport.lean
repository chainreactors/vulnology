import Vulnology.CWE.WebTransport
import Vulnology.CWE.ServletDescriptor

namespace CWE.ServletDescriptor

open WebTransport (Outcome)

def Selected.protectedPage : Selected → Bool
  | .uncovered => false
  | .covered c => c.authorizedRoles.any (!·.isEmpty)

def Selected.requiresConfidentiality : Selected → Bool
  | .uncovered => false
  | .covered c => c.guarantee == some .CONFIDENTIAL

def Selected.consistent (s : Selected) (outcome : Outcome) : Bool := Id.run do
  if outcome == .notDelivered then return true
  let .covered c := s | return true
  if c.authorizedRoles == some [] then return false
  match c.guarantee with
  | some .CONFIDENTIAL => return outcome == .encryptedTransport
  | some .INTEGRAL => return outcome == .integrityOnly || outcome == .encryptedTransport
  | none | some .NONE => return true

end CWE.ServletDescriptor

namespace CWE.WebTransport.Servlet

export ServletDescriptor (Resource Collection Constraint Error Selected patternMatches choose)
namespace Selected
export ServletDescriptor.Selected (protectedPage requiresConfidentiality consistent)
end Selected

end CWE.WebTransport.Servlet
