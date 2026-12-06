import Vulnology.Theories.EventOrder

/-! Resource identities denote lifetime instances, not reusable addresses or
descriptor numbers. History relations refer to actual occurrences. The host
must establish order, complete release accounting and release deadlines. -/
namespace CWE

universe u v w

structure ResourceHistory (Resource : Type u) (Moment : Type v) extends EventOrder.Strict Moment where
  inScope : Resource → Moment → Prop
  acquired : Resource → Moment → Prop
  lifetimeEnded : Resource → Moment → Prop
  released : Resource → Moment → Prop
  expired : Resource → Moment → Prop
  revoked : Resource → Moment → Prop
  operates : Resource → Moment → Prop

abbrev ResourceHistory.AtOrBefore (h : ResourceHistory Resource Moment)
    (earlier current : Moment) : Prop := h.before earlier current ∨ earlier = current

abbrev ResourceHistory.Invalidated (h : ResourceHistory Resource Moment)
    (resource : Resource) (moment : Moment) : Prop :=
  h.released resource moment ∨ h.expired resource moment ∨ h.revoked resource moment

structure ResourceRelease (Resource : Type u) (Moment : Type v) where
  history : ResourceHistory Resource Moment
  releaseDue : Resource → Moment → Prop
  correctRelease : Resource → Moment → Prop

structure MemoryManagement (Allocation : Type u) (Moment : Type v) (Address : Type w) where
  release : ResourceRelease Allocation Moment
  allocates : Allocation → Moment → Address → Prop
  freeCall : Allocation → Moment → Address → Prop
  references : Allocation → Moment → Address → Prop
  availableForReuse : Allocation → Moment → Prop

structure HandleManagement (Handle : Type u) (Moment : Type v) where
  release : ResourceRelease Handle Moment
  opened : Handle → Moment → Prop

structure PointerValidity (Resource : Type u) (Moment : Type v) (Pointer : Type w) where
  history : ResourceHistory Resource Moment
  target : Pointer → Resource
  valid : Pointer → Moment → Prop
  dereferences : Pointer → Moment → Prop

/-- Generic lifecycle control can constrain creation, use, expiration and release.
No resource kind or domain-specific workflow enters the transition system. -/
structure ResourceProtocol (Machine Event Resource : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Machine → Resource → Prop
  controlled : Machine → Resource → Prop

abbrev ResourceProtocol.Safe (p : ResourceProtocol Machine Event Resource) (state : Machine) : Prop :=
  ∀ resource, p.inScope state resource → p.controlled state resource

end CWE
