import Vulnology.CWE.CompressedInputParent

namespace VulnologyTests.Proofs.CompressedInputParent

theorem case_409_to_405_charged_outcome : (
open CWE in ∀ {I O R W : Type} {m : CompressedIntake I O} {p : CompressionReview} {x : ResourceExchange (I × O) R W} (charge : I → O → ResourceImpact R), (∀ i s o, m.mishandled p i s o → x.unbalanced (i,o) (charge i o)) → ImproperHandlingOfHighlyCompressedData m p → AsymmetricResourceConsumption x
) :=
fun charge effect bad => CWE.CompressedIntake.to_exchange charge effect bad

end VulnologyTests.Proofs.CompressedInputParent
