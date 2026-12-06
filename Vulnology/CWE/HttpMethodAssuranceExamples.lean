import Vulnology.CWE.HttpMethodAssurance

namespace CWE.HTTPMethod.Examples

def verbPolicy : Protection Unit := ⟨fun _ => True, fun _ method basis => method = "GET" ∧ basis = .verb⟩
def reviewedPolicy : Protection Unit := ⟨fun _ => True, fun _ method basis => method = "GET" ∧ basis = .handler⟩

def read : Dispatch Unit Unit :=
  ⟨fun _ => some .readOnly, fun _ _ => True, fun _ _ => False, fun _ _ => True⟩

theorem read_only_route : TrustingHTTPPermissionMethods verbPolicy ∧
    ∀ conforms, ¬ InterpretationConflict (read.interaction verbPolicy conforms) () :=
  ⟨⟨⟨(),trivial⟩,fun _ _ => ⟨rfl,rfl⟩⟩, fun _ => correct_integrations_exclude_436 (fun _ _ _ _ _ => trivial)⟩

theorem reviewed_get : reviewedPolicy.certifiesReadOnly () "GET" .handler ∧ ¬ TrustingHTTPPermissionMethods reviewedPolicy :=
  ⟨⟨rfl,rfl⟩, independent (fun _ _ h => by cases h.2)⟩

theorem blocked_other_methods : (∀ method, method ≠ "GET" → ¬ verbPolicy.certifiesReadOnly () method .verb) ∧
    TrustingHTTPPermissionMethods verbPolicy :=
  ⟨fun _ other h => other h.1, read_only_route.1⟩

end CWE.HTTPMethod.Examples
