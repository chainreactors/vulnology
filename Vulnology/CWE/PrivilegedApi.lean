import Vulnology.Mod.CallerSpecification

namespace CWE.PrivilegedAPI

/-- One API call in one calling context. Ordinary authority and the
authority required by this operation are relative to that same context. -/
structure Use (Privilege Outcome Clause : Type) where
  ordinary : Privilege → Prop
  needed : Privilege → Prop
  caller : CallerSpecification.Model Unit Unit Unit Outcome Clause

def Use.extra (u : Use P O C) := ∃ p, u.needed p ∧ ¬ u.ordinary p

end CWE.PrivilegedAPI

namespace CWE

def IncorrectUseOfPrivilegedAPIs (u : PrivilegedAPI.Use P O C) : Prop :=
  u.extra ∧ ImproperFollowingOfSpecificationByCaller u.caller ()

namespace PrivilegedAPI

/-- A finite review for a single invocation. Each obligation keeps its
conformance result and applies to the caller under the stated authority. -/
def observed (ordinary needed : List String) (entered : Bool) (origin : CallerSpecification.Origin)
    (duties : List (String × Bool)) : Use String Unit (String × Bool) where
  ordinary p := p ∈ ordinary
  needed p := p ∈ needed
  caller := {
    behavior := fun d => {
      inScope _ := True
      specified _ _ _ := d ∈ duties
      performs _ _ _ _ := entered = true
      conforms _ _ _ _ := d.2 = true }
    required _ _ _ issuing _ := issuing = origin }

theorem observed_iff (ordinary needed : List String) (entered origin duties) :
    IncorrectUseOfPrivilegedAPIs (observed ordinary needed entered origin duties) ↔
      (∃ p ∈ needed, p ∉ ordinary) ∧ entered = true ∧ ∃ d ∈ duties, d.2 = false := by
  constructor
  · rintro ⟨extra, _, d, _, _, _, _, ⟨applies,_⟩,called,failed⟩
    exact ⟨extra,called,d,applies,Bool.eq_false_iff.mpr failed⟩
  · rintro ⟨extra,called,d,applies,failed⟩
    exact ⟨extra,origin,d,trivial,(),(),(),⟨applies,rfl⟩,called,Bool.eq_false_iff.mp failed⟩

end PrivilegedAPI
end CWE
