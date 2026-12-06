import Vulnology.CWE.ComponentMaintenance
import Vulnology.CWE.ComponentTrust

namespace CWE

theorem unmaintained_component_with_assurance_requirement {m : ComponentMaintenance C A}
    {t : ComponentTrust C E} {c e} (used : t.compositeUse c) (required : t.expects c e)
    (needsProvider : t.sufficient c e → m.serviced c)
    (unmaintained : UseOfUnmaintainedThirdPartyComponent m c) :
    RelianceOnInsufficientlyTrustworthyComponent t c :=
  ⟨used, e, required, fun enough => unmaintained.2.2 (needsProvider enough)⟩

/-- A product can meet its scoped assurance expectations through independently
approved evidence even when its original developer no longer supports the build. -/
theorem maintenance_without_trust_failure :
    ∃ (m : ComponentMaintenance Bool Unit) (t : ComponentTrust Bool Unit),
      t.compositeUse true ∧ UseOfUnmaintainedThirdPartyComponent m true ∧
        ¬ RelianceOnInsufficientlyTrustworthyComponent t true := by
  let m : ComponentMaintenance Bool Unit :=
    ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ _ => False,
      fun _ _ => False, fun _ _ => False⟩
  let t : ComponentTrust Bool Unit := ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ => True⟩
  refine ⟨m, t, ⟨trivial, trivial, false, trivial, by decide⟩, ⟨trivial, trivial, ?_⟩,
    sufficient_for_expectations_excludes_1357 (fun _ _ => trivial)⟩
  rintro ⟨_, _, active | active⟩ <;> exact active

end CWE
