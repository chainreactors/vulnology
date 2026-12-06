import Vulnology.CWE.InformationExposure

/-! Fixed CWE 5.0: 214 concerns actual invocation elements visible to another
process on the same OS; authorization and an actual read are not premises.
526 concerns actual unencrypted sensitive environment-variable storage; neither
invocation nor other-process visibility is required. The two predicates have
independent boundaries and no unconditional implication. -/
namespace CWE

structure ProcessInvocationInformation
    (Occurrence Process System Artifact Information : Type) where
  content : InformationContent Occurrence Artifact Information
  system : Process → System
  existsOnSystem : Process → Prop
  invoked : Occurrence → Process → Prop
  element : Occurrence → Process → Artifact → Prop
  canObserve : Process → Artifact → Prop
  canRecover : Process → Artifact → Information → Prop

def VisibleSensitiveProcessInvocation
    (m : ProcessInvocationInformation Occurrence Process System Artifact Information)
    (occurrence : Occurrence) : Prop :=
  ∃ process observer artifact information,
    m.invoked occurrence process ∧ m.element occurrence process artifact ∧
    m.content.SensitiveAt occurrence artifact information ∧
    m.existsOnSystem observer ∧ observer ≠ process ∧ m.system observer = m.system process ∧
    m.canObserve observer artifact ∧ m.canRecover observer artifact information

structure EnvironmentVariableInformation
    (Occurrence Variable Artifact Information : Type) where
  content : InformationContent Occurrence Artifact Information
  stored : Occurrence → Variable → Artifact → Prop
  unencrypted : Artifact → Information → Prop

def CleartextSensitiveEnvironmentVariable
    (m : EnvironmentVariableInformation Occurrence Variable Artifact Information)
    (occurrence : Occurrence) : Prop :=
  ∃ slot artifact information, m.content.SensitiveAt occurrence artifact information ∧
    m.stored occurrence slot artifact ∧ m.unencrypted artifact information

/-- This needs an actual same-information invocation/visibility alignment.
Taxonomy proximity or environment storage alone cannot supply these premises. -/
theorem environmentStorage_with_visibleInvocation_implies_214
    {e : EnvironmentVariableInformation Occurrence Variable Artifact Information}
    {p : ProcessInvocationInformation Occurrence Process System Artifact Information}
    {storage invocation : Occurrence}
    (alignment : ∀ slot artifact information,
      e.content.SensitiveAt storage artifact information →
      e.stored storage slot artifact → e.unencrypted artifact information →
      ∃ process observer actual,
        p.invoked invocation process ∧ p.element invocation process actual ∧
        p.content.SensitiveAt invocation actual information ∧ p.existsOnSystem observer ∧
        observer ≠ process ∧ p.system observer = p.system process ∧
        p.canObserve observer actual ∧ p.canRecover observer actual information)
    (weakness : CleartextSensitiveEnvironmentVariable e storage) :
    VisibleSensitiveProcessInvocation p invocation := by
  obtain ⟨slot,artifact,information,content,stored,unencrypted⟩ := weakness
  obtain ⟨process,observer,actual,invoked,element,sensitive,present,other,same,visible,recovered⟩ :=
    alignment slot artifact information content stored unencrypted
  exact ⟨process,observer,actual,information,invoked,element,sensitive,present,other,same,visible,recovered⟩

theorem noVisibleSensitiveElement_excludes_214
    {m : ProcessInvocationInformation Occurrence Process System Artifact Information} {occurrence}
    (safe : ∀ process observer artifact information,
      m.invoked occurrence process → m.element occurrence process artifact →
      m.content.SensitiveAt occurrence artifact information → m.existsOnSystem observer →
      observer ≠ process → m.system observer = m.system process →
      m.canObserve observer artifact → ¬ m.canRecover observer artifact information) :
    ¬ VisibleSensitiveProcessInvocation m occurrence := by
  rintro ⟨process,observer,artifact,information,invoked,element,content,present,other,same,visible,recovered⟩
  exact safe process observer artifact information invoked element content present other same visible recovered

theorem noUnencryptedSensitiveEnvironment_excludes_526
    {m : EnvironmentVariableInformation Occurrence Variable Artifact Information} {occurrence}
    (safe : ∀ slot artifact information,
      m.stored occurrence slot artifact → m.content.SensitiveAt occurrence artifact information →
      ¬ m.unencrypted artifact information) :
    ¬ CleartextSensitiveEnvironmentVariable m occurrence := by
  rintro ⟨slot,artifact,information,content,stored,unencrypted⟩
  exact safe slot artifact information stored content unencrypted

end CWE
