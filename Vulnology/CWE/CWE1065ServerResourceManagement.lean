import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace CWE

/-- Each entry is an actual low-level call and the resource operation it
performs. A given call can perform multiple operations. The provided endpoints
are those available to the component on that server for the same operation. -/
structure ServerResources (Component Site Endpoint Server Operation : Type) where
  lowLevelCalls : List (ProhibitedCode.Use Component Site Endpoint × Operation)
  deployed : Component → Server → Prop
  provides : Component → Server → Operation → Endpoint → Prop

def ServerResources.bypassesAPI (m : ServerResources C S T V O)
    (use : ProhibitedCode.Use C S T) (op : O) : Prop :=
  ∃ server, m.deployed use.scope server ∧ (∃ api, m.provides use.scope server op api) ∧
    ¬ m.provides use.scope server op use.target

def RuntimeResourceManagementInServerComponent (m : ServerResources C S T V O) : Prop :=
  ∃ entry ∈ m.lowLevelCalls, m.bypassesAPI entry.1 entry.2

end CWE
