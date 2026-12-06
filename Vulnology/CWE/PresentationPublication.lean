import Vulnology.CWE.CriticalPresentation
import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace CWE.CriticalPresentation

/-- The published contract, when it exists, calls for an adequate UI presentation
at the same critical occurrence. The outcome identifies the actual occurrence. -/
def behavior (m : CriticalPresentation O) : SpecifiedBehavior.Model O Unit Unit O where
  inScope := m.ui
  specified o _ _ := m.critical o
  performs o _ _ actual := actual = o
  conforms _ _ _ actual := m.adequate actual

theorem published_violation {m : CriticalPresentation O} {o : O}
    (p : SpecifiedBehavior.PublishedModel O Unit Unit O S) (s : S)
    (bad : MisrepresentationOfCriticalInformation m o)
    (same : p.behavior s = m.behavior) (published : p.published o s) :
    IncorrectProvisionOfSpecifiedFunctionality p o := by
  apply expected_behavior_violation_establishes_684_when_published published
  rw [same]
  exact ⟨bad.1, (), (), o, bad.2.1, rfl, bad.2.2.1⟩

theorem possible_without_publication :
    ∃ (m : CriticalPresentation Unit) (p : SpecifiedBehavior.PublishedModel Unit Unit Unit Unit Unit),
      MisrepresentationOfCriticalInformation m () ∧ p.behavior () = m.behavior ∧
      ¬ IncorrectProvisionOfSpecifiedFunctionality p () := by
  let m : CriticalPresentation Unit := ⟨fun _ => True, fun _ => True, fun _ => False,
    fun _ facet risk => facet = .origin ∧ risk = .spoofed⟩
  exact ⟨m, ⟨fun _ => m.behavior, fun _ _ => False⟩,
    ⟨trivial, trivial, id, .origin, .spoofed, rfl, rfl⟩, rfl, fun ⟨_, h, _⟩ => h⟩

end CWE.CriticalPresentation
