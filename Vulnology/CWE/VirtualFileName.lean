import Vulnology.Mod.ReferenceResolution

namespace CWE

/-- The occurrence fixes the directory namespace, including the meaning of
direct membership. An observed omission is represented by none; an unknown
handling supplies no observation. -/
structure VirtualFileName (O N D R Handling : Type) where
  reference : ReferenceResolution O N R
  directory : O → N → D
  directlySpecifies : O → D → N → R → Prop
  observed : O → N → Option Handling → Prop
  acceptable : O → N → R → Option Handling → Prop

def VirtualFileName.failure {O N D R H : Type} (m : VirtualFileName O N D R H)
    (o : O) (n : N) (r : R) (h : Option H) : Prop :=
  m.reference.inScope o ∧ m.reference.supplied o n ∧ m.reference.resolves o n r ∧
    ¬ m.directlySpecifies o (m.directory o n) n r ∧ m.observed o n h ∧ ¬ m.acceptable o n r h

def ImproperHandlingOfFileNamesThatIdentifyVirtualResources {O N D R H : Type}
    (m : VirtualFileName O N D R H) (o : O) : Prop := ∃ n r h, m.failure o n r h

theorem VirtualFileName.to_incorrect_resolution {O N D R H : Type} {m : VirtualFileName O N D R H} {o : O}
    (bad : ImproperHandlingOfFileNamesThatIdentifyVirtualResources m o)
    (used : ∀ n r h, m.failure o n r h → m.reference.uses o n r)
    (outside : ∀ n r h, m.failure o n r h → ¬ m.reference.intended o r) :
    IncorrectlyResolvedReference m.reference o := by
  obtain ⟨n,r,h,fail⟩ := bad
  exact ⟨fail.1,n,r,fail.2.1,fail.2.2.1,used n r h fail,outside n r h fail⟩

end CWE
