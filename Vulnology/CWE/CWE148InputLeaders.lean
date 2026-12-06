import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.InputLeaders

/-! CWE-148, Variant. Missing required leaders, malformed leader sequences or
multiple leaders when one is allowed change the actual downstream interpretation.
No special token is required to exist for the missing-leader case. -/
namespace CWE

abbrev ImproperInputLeaderNeutralization
    (m : InputLeaders Input Wire Meaning Token) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem inputLeaderNeutralization_implies_improperSpecialElementNeutralization
    {m : InputLeaders Input Wire Meaning Token} {input}
    (h : ImproperInputLeaderNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
