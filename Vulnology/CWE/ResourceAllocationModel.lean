import Vulnology.CWE.CWE664ResourceControl
import Vulnology.Theories.TraceExtension

/-! CWE-400/770 concern control of limited reusable resources. A small real
allocation can expose a missing mechanism; exhaustion is not the definition.
The supported domain and intended restrictions come from independent policy.
CWE-410 separately compares approved simultaneous legitimate peak demand with
real pool capacity and requires no observed allocation or rejection. -/
namespace CWE

structure LimitedResourceControl (State Event Resource : Type) where
  protocol : ResourceProtocol State Event Resource
  initial : State
  limited : Resource → Prop
  allocation : State → Event → State → Resource → Prop
  maintenance : State → Event → State → Resource → Prop

def ImproperLimitedResourceControl {State Event Resource : Type}
    (m : LimitedResourceControl State Event Resource) : Prop :=
  ∃ history before event after resource,
    TransitionSystem.Runs m.protocol.step m.initial history before ∧
    m.protocol.step before event after ∧
    (m.allocation before event after resource ∨ m.maintenance before event after resource) ∧
    m.limited resource ∧ m.protocol.inScope after resource ∧
    ¬ m.protocol.controlled after resource

structure AllocationRestriction (State Event Resource Actor Site Dimension Candidate : Type) where
  control : LimitedResourceControl State Event Resource
  reusable : Resource → Prop
  allocatesFor : State → Event → State → Resource → Actor → Site → Prop
  required : Site → Actor → Resource → Dimension → Nat → Prop
  supported : Site → Actor → Resource → Dimension → Candidate → Prop
  quantity : Candidate → Dimension → Nat
  applied : State → Event → State → Dimension → Prop
  permits : State → Event → State → Dimension → Candidate → Prop

def RestrictionSound {State Event Resource Actor Site Dimension Candidate : Type}
    (m : AllocationRestriction State Event Resource Actor Site Dimension Candidate)
    (before : State) (event : Event) (after : State) (site : Site) (actor : Actor)
    (resource : Resource) (dimension : Dimension) (bound : Nat) : Prop :=
  ∀ candidate, m.supported site actor resource dimension candidate →
    m.permits before event after dimension candidate → m.quantity candidate dimension ≤ bound

def EffectiveAppliedRestriction {State Event Resource Actor Site Dimension Candidate : Type}
    (m : AllocationRestriction State Event Resource Actor Site Dimension Candidate)
    (before : State) (event : Event) (after : State) (site : Site) (actor : Actor)
    (resource : Resource) (dimension : Dimension) (bound : Nat) : Prop :=
  m.applied before event after dimension ∧
  RestrictionSound m before event after site actor resource dimension bound

def MissingAppliedLimit {State Event Resource Actor Site Dimension Candidate : Type}
    (m : AllocationRestriction State Event Resource Actor Site Dimension Candidate)
    (before : State) (event : Event) (after : State) (dimension : Dimension) : Prop :=
  ¬ m.applied before event after dimension

def IncorrectAppliedLimit {State Event Resource Actor Site Dimension Candidate : Type}
    (m : AllocationRestriction State Event Resource Actor Site Dimension Candidate)
    (before : State) (event : Event) (after : State) (site : Site) (actor : Actor)
    (resource : Resource) (dimension : Dimension) (bound : Nat) : Prop :=
  m.applied before event after dimension ∧
  ¬ RestrictionSound m before event after site actor resource dimension bound

def AllocationWithoutIntendedLimits {State Event Resource Actor Site Dimension Candidate : Type}
    (m : AllocationRestriction State Event Resource Actor Site Dimension Candidate) : Prop :=
  ∃ history before event after resource actor site dimension bound,
    TransitionSystem.Runs m.control.protocol.step m.control.initial history before ∧
    m.control.protocol.step before event after ∧
    m.control.allocation before event after resource ∧
    m.allocatesFor before event after resource actor site ∧
    m.control.limited resource ∧ m.reusable resource ∧
    m.control.protocol.inScope after resource ∧
    m.required site actor resource dimension bound ∧
    ¬ EffectiveAppliedRestriction m before event after site actor resource dimension bound

theorem missingLimit_not_effective {State Event Resource Actor Site Dimension Candidate : Type}
    {m : AllocationRestriction State Event Resource Actor Site Dimension Candidate}
    {before event after site actor resource dimension bound}
    (missing : MissingAppliedLimit m before event after dimension) :
    ¬ EffectiveAppliedRestriction m before event after site actor resource dimension bound :=
  fun effective => missing effective.1

theorem incorrectLimit_not_effective {State Event Resource Actor Site Dimension Candidate : Type}
    {m : AllocationRestriction State Event Resource Actor Site Dimension Candidate}
    {before event after site actor resource dimension bound}
    (incorrect : IncorrectAppliedLimit m before event after site actor resource dimension bound) :
    ¬ EffectiveAppliedRestriction m before event after site actor resource dimension bound :=
  fun effective => incorrect.2 effective.2

/-- The taxonomy edge needs alignment with the same independent control
contract. A label or unrelated parent invariant cannot supply this premise. -/
theorem allocationWithoutLimits_implies_400 {State Event Resource Actor Site Dimension Candidate : Type}
    {m : AllocationRestriction State Event Resource Actor Site Dimension Candidate}
    (aligned : ∀ before event after resource actor site dimension bound,
      m.control.protocol.step before event after →
      m.control.allocation before event after resource →
      m.allocatesFor before event after resource actor site →
      m.required site actor resource dimension bound →
      ¬ EffectiveAppliedRestriction m before event after site actor resource dimension bound →
      ¬ m.control.protocol.controlled after resource)
    (weakness : AllocationWithoutIntendedLimits m) : ImproperLimitedResourceControl m.control := by
  obtain ⟨history,before,event,after,resource,actor,site,dimension,bound,
    prior,step,allocation,onBehalf,limited,_,scope,required,missing⟩ := weakness
  exact ⟨history,before,event,after,resource,prior,step,Or.inl allocation,
    limited,scope,aligned _ _ _ _ _ _ _ _ step allocation onBehalf required missing⟩

theorem limitedControlFailure_implies_664 {State Event Resource : Type}
    {m : LimitedResourceControl State Event Resource}
    (weakness : ImproperLimitedResourceControl m) :
    ImproperResourceControl m.protocol m.initial := by
  obtain ⟨history,before,event,after,resource,prior,step,_,_,scope,broken⟩ := weakness
  exact ⟨history ++ [event],after,prior.snoc step,fun safe => broken (safe resource scope)⟩

structure PeakCapacity (Pool Scenario : Type) where
  limited : Pool → Prop
  capacity : Pool → Nat
  approved : Scenario → Prop
  legitimate : Scenario → Prop
  jointlyFeasible : Scenario → Prop
  simultaneousDemand : Scenario → Pool → Nat

def InsufficientResourcePool {Pool Scenario : Type} (m : PeakCapacity Pool Scenario) : Prop :=
  ∃ pool scenario, m.limited pool ∧ m.approved scenario ∧ m.legitimate scenario ∧
    m.jointlyFeasible scenario ∧ m.capacity pool < m.simultaneousDemand scenario pool

theorem adequateCapacity_excludes_410 {Pool Scenario : Type} {m : PeakCapacity Pool Scenario}
    (adequate : ∀ pool scenario, m.limited pool → m.approved scenario →
      m.legitimate scenario → m.jointlyFeasible scenario →
      m.simultaneousDemand scenario pool ≤ m.capacity pool) : ¬ InsufficientResourcePool m := by
  rintro ⟨pool,scenario,limited,approved,legitimate,feasible,excess⟩
  exact (Nat.not_lt_of_ge (adequate _ _ limited approved legitimate feasible)) excess

end CWE
