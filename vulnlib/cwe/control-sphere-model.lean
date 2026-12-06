/-! CWE-668 (5.0, Class/Simple/Draft) has Discouraged mapping usage. This
contract describes exposure semantics, never automatic root-cause selection.

A sphere is an actual resource/behavior surface for an actor or group. Keep
the whole product-provided tuple together; projections are not a Cartesian
product. Intended authority is independent and belongs to the same original
observation and security context. Spheres may overlap. Unknown is not denial.
No sensitivity, completed I/O, permission assignment or filesystem premise is
part of the literal description. Concrete views must establish actual product
provision, not merely supply a sphere name or a configured permission. -/
namespace CWE

structure ControlSphereExposure (Observation Sphere Actor Resource Behavior : Type) where
  provided : Observation → Sphere → Actor → Resource → Behavior → Prop
  intended : Observation → Sphere → Actor → Resource → Behavior → Option Bool

def ControlSphereExposure.ExposedAt
    (m : ControlSphereExposure Observation Sphere Actor Resource Behavior)
    (observation : Observation) (sphere : Sphere) (actor : Actor)
    (resource : Resource) (behavior : Behavior) : Prop :=
  m.provided observation sphere actor resource behavior ∧
    m.intended observation sphere actor resource behavior = some false

def ExposureOfResourceToWrongSphere
    (m : ControlSphereExposure Observation Sphere Actor Resource Behavior)
    (observation : Observation) : Prop :=
  ∃ sphere actor resource behavior, m.ExposedAt observation sphere actor resource behavior

/-- These are projections of actual provision, not a complete host role
roster. Their independent witnesses cannot be multiplied into new tuples. -/
def ControlSphereExposure.actors
    (m : ControlSphereExposure Observation Sphere Actor Resource Behavior)
    (observation : Observation) (sphere : Sphere) (actor : Actor) : Prop :=
  ∃ resource behavior, m.provided observation sphere actor resource behavior

def ControlSphereExposure.resources
    (m : ControlSphereExposure Observation Sphere Actor Resource Behavior)
    (observation : Observation) (sphere : Sphere) (resource : Resource) : Prop :=
  ∃ actor behavior, m.provided observation sphere actor resource behavior

def ControlSphereExposure.behaviors
    (m : ControlSphereExposure Observation Sphere Actor Resource Behavior)
    (observation : Observation) (sphere : Sphere) (behavior : Behavior) : Prop :=
  ∃ actor resource, m.provided observation sphere actor resource behavior

theorem actual_unintended_provision_is_668
    {m : ControlSphereExposure Observation Sphere Actor Resource Behavior}
    {observation sphere actor resource behavior}
    (actual : m.provided observation sphere actor resource behavior)
    (denied : m.intended observation sphere actor resource behavior = some false) :
    ExposureOfResourceToWrongSphere m observation :=
  ⟨sphere,actor,resource,behavior,actual,denied⟩

theorem no_unintended_provision_excludes_668
    {m : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation}
    (separated : ∀ sphere actor resource behavior,
      m.provided observation sphere actor resource behavior →
      m.intended observation sphere actor resource behavior ≠ some false) :
    ¬ ExposureOfResourceToWrongSphere m observation := by
  rintro ⟨sphere,actor,resource,behavior,actual,denied⟩
  exact separated sphere actor resource behavior actual denied

theorem no_actual_provision_excludes_668
    {m : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation}
    (absent : ∀ sphere actor resource behavior,
      ¬ m.provided observation sphere actor resource behavior) :
    ¬ ExposureOfResourceToWrongSphere m observation := by
  apply no_unintended_provision_excludes_668
  intro sphere actor resource behavior actual
  exact False.elim (absent sphere actor resource behavior actual)

theorem approved_actual_provision_excludes_668
    {m : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation}
    (approved : ∀ sphere actor resource behavior,
      m.provided observation sphere actor resource behavior →
      m.intended observation sphere actor resource behavior = some true) :
    ¬ ExposureOfResourceToWrongSphere m observation := by
  apply no_unintended_provision_excludes_668
  intro sphere actor resource behavior actual denied
  rw [approved sphere actor resource behavior actual] at denied
  cases denied

/-- This excludes a confirmed witness, not a claim of actual approval,
availability or safety. A concrete unknown inspection must retain its error. -/
theorem unknown_intent_excludes_confirmed_668
    {m : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation}
    (unknown : ∀ sphere actor resource behavior,
      m.intended observation sphere actor resource behavior = none) :
    ¬ ExposureOfResourceToWrongSphere m observation := by
  apply no_unintended_provision_excludes_668
  intro sphere actor resource behavior _ denied
  rw [unknown sphere actor resource behavior] at denied
  cases denied

end CWE
