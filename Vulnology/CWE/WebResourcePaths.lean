import Vulnology.CWE.WebResourceAuthorization
import Vulnology.CWE.RestrictedPaths

namespace CWE.WebResourceAuthorization

/-- The target includes the resource and context of this same request. The
last premise connects sufficient *combined* defenses on its route to the
authorization obligation. Checking one failed component cannot supply it. -/
theorem to_424 {m : Model R} {r} (gap : DirectRequest m r)
    {routes : RestrictedPaths P R C} {p} (possible : routes.possible p r)
    (required : m.restricted r → m.authorization.Applies r → routes.required p r)
    (adequate : routes.Covered p r → m.adequate r) : ImproperProtectionOfAlternatePath routes :=
  ⟨p, r, possible, required gap.2.1 gap.2.2.1, fun covered => gap.2.2.2 (adequate covered)⟩

/-- A restricted non-Web function can have a reachable unprotected entry. -/
theorem non_web_path :
    let e : Assessment := ⟨none, true, true, true, false, some true, true⟩
    let paths : RestrictedPaths Unit Unit Unit :=
      { Protection.single (fun _ => True) (fun _ => True) (fun _ => e.model.adequate ()) with
        possible := fun _ _ => True }
    ImproperProtectionOfAlternatePath paths ∧ ¬ DirectRequest e.model () := by
  dsimp only
  refine ⟨⟨(), (), trivial, trivial, ?_⟩, by decide⟩
  rintro ⟨_, _, _, d, decision, sound, _⟩
  cases decision
  exact Bool.noConfusion (sound rfl)

end CWE.WebResourceAuthorization
