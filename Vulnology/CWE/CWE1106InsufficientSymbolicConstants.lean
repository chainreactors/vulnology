import Vulnology.CWE.LiteralConstants

namespace CWE

/-- Evolution requirements concern the use site, independently of its value or
the implementation's choice of notation. An arbitrary literal is insufficient. -/
def InsufficientUseOfSymbolicConstants {Site Value Symbol : Type}
    (uses : List (LiteralConstants.Use Site Value Symbol)) (mayNeedChange : Site → Prop) : Prop :=
  LiteralConstants.containsLiteralWhere uses mayNeedChange

instance {Site Value Symbol : Type} [DecidableEq Site] [DecidableEq Value] [DecidableEq Symbol]
    (uses : List (LiteralConstants.Use Site Value Symbol)) (mayNeedChange : Site → Prop)
    [DecidablePred mayNeedChange] : Decidable (InsufficientUseOfSymbolicConstants uses mayNeedChange) := by
  unfold InsufficientUseOfSymbolicConstants
  infer_instance

theorem stableLiteralUses_exclude_insufficientSymbolicConstants
    {uses : List (LiteralConstants.Use Site Value Symbol)} {mayNeedChange : Site → Prop}
    (stable : ∀ use ∈ uses, ¬ mayNeedChange use.site) :
    ¬ InsufficientUseOfSymbolicConstants uses mayNeedChange := by
  exact LiteralConstants.noRelevantUses_excludes_literal stable

theorem symbolicUses_exclude_insufficientSymbolicConstants
    {uses : List (LiteralConstants.Use Site Value Symbol)} {mayNeedChange : Site → Prop}
    (symbolic : ∀ use ∈ uses, use.form ≠ .literal) :
    ¬ InsufficientUseOfSymbolicConstants uses mayNeedChange := by
  exact LiteralConstants.symbolicUses_excludes_literal symbolic

end CWE
