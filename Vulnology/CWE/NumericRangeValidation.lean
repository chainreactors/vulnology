import Vulnology.CWE.IntegerRange
import Vulnology.CWE.ValidationSite

/-! The same value and approved range at one validation occurrence. Upper and
lower verdicts remain independent of the final admission decision. A lower
verdict can also come from a still-valid earlier check or proved type invariant;
the host must bind that evidence, not infer it from a local branch label. -/
namespace CWE

structure NumericRangeValidation (Input : Type u) where
  site : ValidationSite Input
  range : Input → IntegerRange
  value : Input → Int
  upperCheck : Input → Option Bool
  lowerCheck : Input → Option Bool

def NumericRangeValidation.upperValidation (m : NumericRangeValidation Input) : InputValidation Input where
  site := { m.site with check := m.upperCheck }
  property := fun input => m.value input ≤ (m.range input).upper

def NumericRangeValidation.lowerValidation (m : NumericRangeValidation Input) : InputValidation Input where
  site := { m.site with check := m.lowerCheck }
  property := fun input => (m.range input).lower ≤ m.value input

abbrev NumericRangeValidation.MaximumVerified (m : NumericRangeValidation Input) (input : Input) : Prop :=
  m.upperValidation.Correct input ∧ m.upperCheck input = some true

abbrev NumericRangeValidation.MinimumVerified (m : NumericRangeValidation Input) (input : Input) : Prop :=
  Decision.Sound (m.lowerValidation.property input) (m.lowerCheck input)

theorem rangeChecks_with_enforcement_imply_bounds
    {m : NumericRangeValidation Input} {input}
    (upper : m.upperValidation.Correct input) (lower : m.MinimumVerified input)
    (enforced : m.site.check input = some true →
      m.upperCheck input = some true ∧ m.lowerCheck input = some true)
    (accepted : m.site.check input = some true) : (m.range input).Contains (m.value input) :=
  ⟨Decision.sound_accepted_implies_property lower (enforced accepted).2,
    Decision.accepted_implies_property upper (enforced accepted).1⟩

end CWE
