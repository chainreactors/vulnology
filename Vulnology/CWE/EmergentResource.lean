import Vulnology.CWE.CWE664ResourceControl
import Vulnology.CWE.ControlSphereModel
import Vulnology.Theories.TraceExtension

namespace CWE.EmergentResource

/-- A resource denotes one instance, including a derived capability when it
has a lifetime of its own. The origin may be absent for ordinary product
behavior. Causal attribution and original design intent are separate inputs. -/
structure Model (State Event Resource Sphere Actor Use : Type) where
  lifecycle : ResourceProtocol State Event Resource
  existsAt : State → Resource → Prop
  formedBy : State → Event → State → Option Resource → Resource → Prop
  explicitlyRequested : State → Event → Resource → Option Bool
  designIntended : Event → Resource → Option Bool
  threatActor : State → Actor → Prop
  access : ControlSphereExposure State Sphere Actor Resource Use

structure Formation (m : Model S E R G A U) (before : S) (event : E) (after : S)
    (origin : Option R) (resource : R) : Prop where
  occurred : m.lifecycle.step before event after
  attributed : m.formedBy before event after origin resource
  fresh : ¬ m.existsAt before resource
  present : m.existsAt after resource
  distinct : origin ≠ some resource
  indirect : m.explicitlyRequested before event resource = some false

end CWE.EmergentResource

namespace CWE
open EmergentResource

/-- The usable capability, the denied policy, and the unexpected new resource
refer to the same post-state and resource instance. Completed misuse is unnecessary. -/
def CreationOfEmergentResource (m : Model S E R G A U) (before : S) (event : E) (after : S) : Prop :=
  ∃ origin resource sphere actor use, Formation m before event after origin resource ∧
    m.designIntended event resource = some false ∧ m.threatActor after actor ∧
    m.access.ExposedAt after sphere actor resource use

namespace EmergentResource

theorem no_formation {m : Model S E R G A U} {b e a}
    (none : ∀ o r, ¬ Formation m b e a o r) : ¬ CreationOfEmergentResource m b e a := by
  rintro ⟨o,r,_,_,_,formed,_⟩
  exact none o r formed

theorem expected_formation {m : Model S E R G A U} {b e a}
    (expected : ∀ o r, Formation m b e a o r → m.designIntended e r = some true) :
    ¬ CreationOfEmergentResource m b e a := by
  rintro ⟨o,r,_,_,_,formed,unexpected,_⟩
  rw [expected o r formed] at unexpected
  cases unexpected

theorem no_denied_capability {m : Model S E R G A U} {b e a}
    (separated : ∀ o r, Formation m b e a o r → ∀ g actor use,
      m.threatActor a actor → ¬ m.access.ExposedAt a g actor r use) :
    ¬ CreationOfEmergentResource m b e a := by
  rintro ⟨o,r,g,actor,use,formed,_,relevant,exposed⟩
  exact separated o r formed g actor use relevant exposed

theorem to_664 {m : Model S E R G A U} {initial b e a trace}
    (finding : CreationOfEmergentResource m b e a)
    (reached : TransitionSystem.Runs m.lifecycle.step initial trace b)
    (scope : ∀ o r, Formation m b e a o r → m.lifecycle.inScope a r)
    (control : ∀ r g actor use, m.lifecycle.controlled a r → m.threatActor a actor →
      ¬ m.access.ExposedAt a g actor r use) : ImproperResourceControl m.lifecycle initial := by
  obtain ⟨o,r,g,actor,use,formed,_,relevant,exposed⟩ := finding
  exact ⟨trace ++ [e],a,reached.snoc formed.occurred,fun safe =>
    control r g actor use (safe r (scope o r formed)) relevant exposed⟩

/-- A finite uniform projection for a single selected occurrence. Resource
false is the managed instance, true the candidate. Actor and use are fixed by
the projection. An unrestricted host can contain other actors and resources. -/
structure Sample where
  actual : Bool := true
  formed : Bool := true
  prior : Bool := false
  present : Bool := true
  origin : Option Bool := some false
  direct : Option Bool := some false
  design : Option Bool := some false
  relevant : Bool := true
  capable : Bool := true
  policy : Option Bool := some false

def Sample.model (s : Sample) : Model Bool Unit Bool Unit Unit Unit where
  lifecycle := ⟨fun b _ a => b = false ∧ a = true ∧ s.actual = true,
                fun _ _ => True, fun _ _ => True⟩
  existsAt a r := r = false ∨ (if a then s.present else s.prior) = true
  formedBy _ _ _ o r := s.formed = true ∧ o = s.origin ∧ r = true
  explicitlyRequested _ _ _ := s.direct
  designIntended _ _ := s.design
  threatActor _ _ := s.relevant = true
  access := ⟨fun _ _ _ r _ => r = true ∧ s.capable = true, fun _ _ _ _ _ => s.policy⟩

abbrev Sample.finding (s : Sample) := CreationOfEmergentResource s.model false () true

theorem Sample.finding_iff (s : Sample) : s.finding ↔
    s.actual = true ∧ s.formed = true ∧ s.prior = false ∧ s.present = true ∧
    s.origin ≠ some true ∧ s.direct = some false ∧ s.design = some false ∧
    s.relevant = true ∧ s.capable = true ∧ s.policy = some false := by
  constructor
  · rintro ⟨o,r,_,_,_,f,d,t,⟨⟨_,c⟩,p⟩⟩
    obtain ⟨formed,rfl,rfl⟩ := f.attributed
    exact ⟨f.occurred.2.2,formed,by simpa [Sample.model] using f.fresh,
      by simpa [Sample.model] using f.present,f.distinct,f.indirect,d,t,c,p⟩
  · rintro ⟨a,f,b,p,i,r,d,t,c,q⟩
    exact ⟨s.origin,true,(),(),(),⟨⟨rfl,rfl,a⟩,⟨f,rfl,rfl⟩,by simp [Sample.model,b],
      by simp [Sample.model,p],i,r⟩,d,t,⟨rfl,c⟩,q⟩

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

theorem without_lifecycle_obligation : ({} : Sample).finding ∧
    ¬ ImproperResourceControl ({} : Sample).model.lifecycle false :=
  ⟨by decide, resourceInvariant_excludes_improperResourceControl _
      (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)⟩

end EmergentResource
end CWE
