import Vulnology.CWE.VirtualFileName

namespace CWE.StreamFork

inductive Kind where
  | ordinary | ntfsUnnamed | ntfsNamed | hfsData | hfsResource
  deriving DecidableEq, BEq

def Kind.hfs : Kind → Bool
  | .hfsData | .hfsResource => true
  | _ => false

/-- Resource identifies the file and its particular stream/fork together.
A stream use can be observed through a handle without a supplied filename. -/
structure Model (O N D R H : Type) extends VirtualFileName O N D R H where
  part : O → R → Option Kind
  specialPath : O → N → R → Prop
  used : O → R → Option Bool
  mustPrevent : O → R → Option Bool
  mustDetect : O → R → Option Bool
  detected : O → R → Option Bool

def Model.failedADS (m : Model O N D R H) (o : O) (r : R) : Prop :=
  m.part o r = some .ntfsNamed ∧ m.used o r = some true ∧
    (m.mustPrevent o r = some true ∨ (m.mustDetect o r = some true ∧ m.detected o r = some false))

end CWE.StreamFork

namespace CWE

def ImproperHandlingOfWindowsAlternateDataStreams (m : StreamFork.Model O N D R H) (o : O) : Prop :=
  ∃ r, m.failedADS o r

def ImproperHandlingOfHFSForkPaths (m : StreamFork.Model O N D R H) (o : O) : Prop :=
  ∃ n r h k, m.part o r = some k ∧ k.hfs = true ∧ m.specialPath o n r ∧ m.toVirtualFileName.failure o n r h

namespace StreamFork

theorem windows_to_66 (m : Model O N D R H) (o : O) (bad : ImproperHandlingOfWindowsAlternateDataStreams m o)
    (scope : m.reference.inScope o)
    (binding : ∀ r, m.failedADS o r → ∃ n, m.reference.supplied o n ∧ m.reference.resolves o n r ∧
      ¬ m.directlySpecifies o (m.directory o n) n r ∧ ∃ h, m.observed o n h ∧ ¬ m.acceptable o n r h) :
    ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName o := by
  obtain ⟨r,failure⟩ := bad
  obtain ⟨n,supplied,resolved,indirect,h,seen,wrong⟩ := binding r failure
  exact ⟨n,r,h,scope,supplied,resolved,indirect,seen,wrong⟩

theorem hfs_to_66 (m : Model O N D R H) (o : O) (bad : ImproperHandlingOfHFSForkPaths m o) :
    ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName o := by
  obtain ⟨n,r,h,_,_,_,_,wrong⟩ := bad
  exact ⟨n,r,h,wrong⟩

structure Assessment where
  name : String
  part : Option Kind
  supplied : Bool
  resolved : Bool
  listed : Bool
  special : Bool
  handled : Option Bool
  policy : Option Bool
  used : Option Bool
  prevent : Option Bool
  detect : Option Bool
  detected : Option Bool

def Assessment.model (e : Assessment) : Model Unit String Unit Unit Bool where
  reference := {
    inScope := fun _ => True
    supplied := fun _ n => n = e.name ∧ e.supplied = true
    resolves := fun _ n _ => n = e.name ∧ e.resolved = true
    uses := fun _ _ _ => e.used = some true
    intended := fun _ _ => e.policy = some true }
  directory _ _ := ()
  directlySpecifies _ _ _ _ := e.listed = true
  observed _ _ h := e.handled.isSome ∧ h = e.handled
  acceptable _ _ _ h := ∀ p, e.policy = some p → h = some p
  part _ _ := e.part
  specialPath _ n _ := n = e.name ∧ e.special = true
  used _ _ := e.used
  mustPrevent _ _ := e.prevent
  mustDetect _ _ := e.detect
  detected _ _ := e.detected

theorem Assessment.windows_iff (e : Assessment) : ImproperHandlingOfWindowsAlternateDataStreams e.model () ↔
    e.part = some .ntfsNamed ∧ e.used = some true ∧
      (e.prevent = some true ∨ (e.detect = some true ∧ e.detected = some false)) := by
  simp [ImproperHandlingOfWindowsAlternateDataStreams,Model.failedADS,Assessment.model]

theorem Assessment.hfs_iff (e : Assessment) : ImproperHandlingOfHFSForkPaths e.model () ↔
    (e.part = some .hfsData ∨ e.part = some .hfsResource) ∧ e.special = true ∧
    e.supplied = true ∧ e.resolved = true ∧ e.listed = false ∧ ∃ x y, e.handled = some x ∧ e.policy = some y ∧ x ≠ y := by
  constructor
  · rintro ⟨n,_,h,k,part,hfs,⟨_,special⟩,_,⟨_,supplied⟩,⟨_,resolved⟩,unlisted,⟨seen,chosen⟩,wrong⟩
    change e.part = some k at part
    have kind : e.part = some .hfsData ∨ e.part = some .hfsResource := by
      cases k <;> simp_all [Kind.hfs]
    have listed : e.listed = false := by simpa [Assessment.model] using unlisted
    refine ⟨kind,special,supplied,resolved,listed,?_⟩
    change e.handled.isSome at seen
    change ¬ (∀ p, e.policy = some p → h = some p) at wrong
    cases val : e.handled with
    | none => simp [val] at seen
    | some x =>
      cases pol : e.policy with
      | none => simp [pol] at wrong
      | some y => exact ⟨x,y,rfl,rfl,fun eq => wrong (by simp [pol,chosen,val,eq])⟩
  · rintro ⟨kind,special,supplied,resolved,listed,x,y,actual,intent,wrong⟩
    have failure : e.model.toVirtualFileName.failure () e.name () (some x) := by
      exact ⟨trivial,⟨rfl,supplied⟩,⟨rfl,resolved⟩,by simp [Assessment.model,listed],
        ⟨by simp [Assessment.model,actual],actual.symm⟩,fun ok => wrong (Option.some.inj (ok y intent))⟩
    rcases kind with kind | kind
    · exact ⟨e.name,(),some x,.hfsData,kind,rfl,⟨rfl,special⟩,failure⟩
    · exact ⟨e.name,(),some x,.hfsResource,kind,rfl,⟨rfl,special⟩,failure⟩

instance (e : Assessment) : Decidable (ImproperHandlingOfWindowsAlternateDataStreams e.model ()) :=
  decidable_of_iff _ e.windows_iff.symm
instance (e : Assessment) : Decidable (ImproperHandlingOfHFSForkPaths e.model ()) :=
  decidable_of_iff _ e.hfs_iff.symm

def sample : Assessment := ⟨"record",some .ntfsNamed,false,false,false,false,none,none,some true,some false,some true,some false⟩

theorem handle_only : ImproperHandlingOfWindowsAlternateDataStreams sample.model () ∧
    ¬ ImproperHandlingOfFileNamesThatIdentifyVirtualResources sample.model.toVirtualFileName () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,_,_,⟨_,supplied⟩,_⟩
  simp [Assessment.model,sample] at supplied

def otherVirtual : Assessment :=
  {sample with part := some .ordinary, supplied := true, resolved := true, special := true, handled := some true, policy := some false}

theorem independent_fork : ImproperHandlingOfFileNamesThatIdentifyVirtualResources otherVirtual.model.toVirtualFileName () ∧
    ¬ ImproperHandlingOfHFSForkPaths otherVirtual.model () := by
  refine ⟨?_,by decide⟩
  exact ⟨otherVirtual.name,(),some true,trivial,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by change ¬ (false = true); decide,
    ⟨rfl,rfl⟩,fun ok => Bool.noConfusion (Option.some.inj (ok false rfl))⟩

end StreamFork
end CWE
