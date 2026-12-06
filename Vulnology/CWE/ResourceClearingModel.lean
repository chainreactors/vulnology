import Vulnology.CWE.InformationExposure

/-! Fixed CWE 5.0: 226 concerns residual information at a real reuse or
critical-state boundary. 244's exact description concerns realloc on a buffer
that contains sensitive information; success, movement and an actual read are
not extra premises. A taxonomy edge alone proves no actual release boundary. -/
namespace CWE

structure ResourceClearing (Occurrence Resource Artifact Information : Type) where
  content : InformationContent Occurrence Artifact Information
  resource : Artifact → Resource
  releasedForReuse : Occurrence → Artifact → Prop
  criticalTransition : Occurrence → Artifact → Prop
  mustRemove : Occurrence → Artifact → Information → Prop

def SensitiveInformationNotClearedBeforeReuse
    (m : ResourceClearing Occurrence Resource Artifact Information) (occurrence : Occurrence) : Prop :=
  ∃ artifact information, m.content.SensitiveAt occurrence artifact information ∧
    (m.releasedForReuse occurrence artifact ∨ m.criticalTransition occurrence artifact) ∧
    m.mustRemove occurrence artifact information

structure HeapReallocation (Occurrence Resource Artifact Information : Type) where
  content : InformationContent Occurrence Artifact Information
  resource : Artifact → Resource
  heap : Artifact → Prop
  invokesRealloc : Occurrence → Artifact → Prop

def SensitiveHeapBufferReallocation
    (m : HeapReallocation Occurrence Resource Artifact Information) (occurrence : Occurrence) : Prop :=
  ∃ artifact information, m.content.SensitiveAt occurrence artifact information ∧
    m.heap artifact ∧ m.invokesRealloc occurrence artifact

/-- Same actual information and storage must survive at a proved release
boundary with an independent removal obligation. Failed and in-place calls
cannot manufacture these premises from their classification as 244. -/
theorem movingReallocationResidual_implies_226
    {r : HeapReallocation Occurrence Resource Artifact Information}
    {c : ResourceClearing Occurrence Resource Artifact Information} {call}
    (alignment : ∀ original information, r.content.SensitiveAt call original information →
      r.heap original → r.invokesRealloc call original →
      ∃ boundary residual, r.resource original = c.resource residual ∧
        c.content.SensitiveAt boundary residual information ∧
        c.releasedForReuse boundary residual ∧ c.mustRemove boundary residual information)
    (weakness : SensitiveHeapBufferReallocation r call) :
    ∃ boundary, SensitiveInformationNotClearedBeforeReuse c boundary := by
  obtain ⟨original,information,content,heap,invoked⟩ := weakness
  obtain ⟨boundary,residual,_,remaining,released,required⟩ :=
    alignment original information content heap invoked
  exact ⟨boundary,residual,information,remaining,Or.inl released,required⟩

theorem noRequiredResidual_excludes_226
    {m : ResourceClearing Occurrence Resource Artifact Information} {occurrence}
    (cleared : ∀ artifact information,
      (m.releasedForReuse occurrence artifact ∨ m.criticalTransition occurrence artifact) →
      m.mustRemove occurrence artifact information → ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ SensitiveInformationNotClearedBeforeReuse m occurrence := by
  rintro ⟨artifact,information,content,boundary,required⟩
  exact cleared artifact information boundary required content

theorem noSensitiveReallocInput_excludes_244
    {m : HeapReallocation Occurrence Resource Artifact Information} {occurrence}
    (public : ∀ artifact information, m.invokesRealloc occurrence artifact →
      ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ SensitiveHeapBufferReallocation m occurrence := by
  rintro ⟨artifact,information,content,_,invoked⟩
  exact public artifact information invoked content

end CWE
