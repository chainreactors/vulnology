import Vulnology.CWE.LiteralConstants

namespace CWE

/-- A security-critical use employs a hard-coded value instead of a symbolic
constant. The criticality requirement belongs to the use site, not the value. -/
def UseOfHardCodedSecurityRelevantConstants {Site Value Symbol : Type}
    (uses : List (LiteralConstants.Use Site Value Symbol)) (securityCritical : Site → Prop) : Prop :=
  LiteralConstants.containsLiteralWhere uses securityCritical

instance {Site Value Symbol : Type} [DecidableEq Site] [DecidableEq Value] [DecidableEq Symbol]
    (uses : List (LiteralConstants.Use Site Value Symbol)) (securityCritical : Site → Prop)
    [DecidablePred securityCritical] : Decidable (UseOfHardCodedSecurityRelevantConstants uses securityCritical) := by
  unfold UseOfHardCodedSecurityRelevantConstants
  infer_instance

theorem nonCriticalUses_exclude_hardCodedSecurityConstants
    {uses : List (LiteralConstants.Use Site Value Symbol)} {securityCritical : Site → Prop}
    (nonCritical : ∀ use ∈ uses, ¬ securityCritical use.site) :
    ¬ UseOfHardCodedSecurityRelevantConstants uses securityCritical :=
  LiteralConstants.noRelevantUses_excludes_literal nonCritical

theorem symbolicUses_exclude_hardCodedSecurityConstants
    {uses : List (LiteralConstants.Use Site Value Symbol)} {securityCritical : Site → Prop}
    (symbolic : ∀ use ∈ uses, use.form ≠ .literal) :
    ¬ UseOfHardCodedSecurityRelevantConstants uses securityCritical :=
  LiteralConstants.symbolicUses_excludes_literal symbolic

end CWE
