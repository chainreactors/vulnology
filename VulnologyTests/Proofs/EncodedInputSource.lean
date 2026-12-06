import Vulnology.CWE.EncodedInputSource

namespace VulnologyTests.Proofs.EncodedInputSource

theorem encoding_canonical_schemes : (
open CWE CWE.EncodedInput in Source.scheme "utf8" = .ok .utf8 ∧ Source.scheme "latin_1" = .ok .latin1 ∧ Source.scheme "other" = .error .codecIdentity
) :=
⟨rfl,rfl,rfl⟩

end VulnologyTests.Proofs.EncodedInputSource
