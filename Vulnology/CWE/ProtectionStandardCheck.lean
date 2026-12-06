import Vulnology.CWE.ProtectionMechanism
import Vulnology.CWE.StandardCheck

namespace CWE.Protection

/-- Bind the *observed* nonconforming check to its defense objective. A
standard can have requirements, including compatibility requirements, which
are unnecessary for a particular defense. -/
theorem standard_failure {s : StandardCheck.Model P Check Scenario Result Standard} {p : P}
    {m : Protection P T C} {t : T} (needed : m.required p t)
    (necessary : m.Covered p t → ∀ kind std check scenario actual,
      (s.design.behavior std).inScope p →
      (s.design.behavior std).specified p check scenario →
      s.design.required p check scenario kind std → s.securityRelevant p check scenario std →
      (s.design.behavior std).performs p check scenario actual →
      (s.behavior std).conforms p check scenario actual)
    (wrong : ImproperlyImplementedSecurityCheckForStandard s p) : ProtectionMechanismFailure m p t := by
  obtain ⟨kind, std, inside, check, scenario, actual, ⟨spec, req, sec⟩, seen, incorrect⟩ := wrong
  exact ⟨needed, fun covered => incorrect (necessary covered kind std check scenario actual inside spec req sec seen)⟩

/-- For any observed standard violation an independently sufficient mechanism
can protect the same context, even when protection is required there. -/
theorem standard_with_effective_alternative {s : StandardCheck.Model P Check Scenario Result Standard} {p : P}
    (wrong : ImproperlyImplementedSecurityCheckForStandard s p) :
    ∃ m : Protection P Unit Unit, ImproperlyImplementedSecurityCheckForStandard s p ∧
      m.required p () ∧ ¬ ProtectionMechanismFailure m p () := by
  let m : Protection P Unit Unit := single (fun _ => True) (fun _ => True) (fun _ => True)
  exact ⟨m, wrong, trivial, effective (m := m) (c := ()) trivial trivial trivial⟩

end CWE.Protection
