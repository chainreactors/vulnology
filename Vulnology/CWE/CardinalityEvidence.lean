/-! Shared evidence predicates for inventories with independent policies. -/
namespace CWE.CardinalityEvidence

def uniqueKeys {Key Value : Type} (entries : List (Key × Value)) : Prop := (entries.map Prod.fst).Nodup

instance {Key Value : Type} [DecidableEq Key] (entries : List (Key × Value)) : Decidable (uniqueKeys entries) := by
  unfold uniqueKeys
  infer_instance

end CWE.CardinalityEvidence
