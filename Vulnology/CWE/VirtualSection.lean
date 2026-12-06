import Vulnology.CWE.VirtualFileName

namespace CWE.VirtualFileName

/-- One lookup in an archive. A publication and an enumeration are separate
observations; enumerating an empty directory is an actual access. -/
structure Section where
  name : String
  present : Bool
  directory : Bool
  listed : Bool
  published : Option String
  expected : Option String
  enumerated : Bool

def Section.model (e : Section) (inside : Bool) : VirtualFileName Unit String Unit String String where
  reference := {
    inScope := fun _ => True
    supplied := fun _ n => n = e.name
    resolves := fun _ n r => n = e.name ∧ r = e.name ∧ e.present = true ∧ e.directory = true
    uses := fun _ n r => n = e.name ∧ r = e.name ∧ e.enumerated = true
    intended := fun _ r => r = e.name ∧ inside = true }
  directory _ _ := ()
  directlySpecifies _ _ n r := n = e.name ∧ r = e.name ∧ e.listed = true
  observed _ n h := n = e.name ∧ h = e.published
  acceptable _ _ _ h := h = e.expected

theorem Section.failure_iff (e : Section) (inside : Bool) :
    ImproperHandlingOfFileNamesThatIdentifyVirtualResources (e.model inside) () ↔
    e.present = true ∧ e.directory = true ∧ e.listed = false ∧ e.published ≠ e.expected := by
  constructor
  · rintro ⟨_,_,_,_,rfl,⟨_,rfl,present,directory⟩,unlisted,⟨_,rfl⟩,wrong⟩
    refine ⟨present,directory,?_,wrong⟩
    cases listed : e.listed with
    | false => rfl
    | true => exact False.elim (unlisted ⟨rfl,rfl,listed⟩)
  · rintro ⟨present,directory,unlisted,wrong⟩
    exact ⟨e.name,e.name,e.published,trivial,rfl,⟨rfl,rfl,present,directory⟩,
      fun h => Bool.noConfusion (unlisted.symm.trans h.2.2),⟨rfl,rfl⟩,wrong⟩

theorem Section.parent_iff (e : Section) (inside : Bool) :
    IncorrectlyResolvedReference (e.model inside).reference () ↔
    e.present = true ∧ e.directory = true ∧ e.enumerated = true ∧ inside = false := by
  constructor
  · rintro ⟨_,_,_,rfl,⟨_,rfl,present,directory⟩,⟨_,_,used⟩,outside⟩
    refine ⟨present,directory,used,?_⟩
    cases inside with
    | false => rfl
    | true => exact False.elim (outside ⟨rfl,rfl⟩)
  · rintro ⟨present,directory,used,rfl⟩
    exact ⟨trivial,e.name,e.name,rfl,⟨rfl,rfl,present,directory⟩,⟨rfl,rfl,used⟩,fun h => Bool.noConfusion h.2⟩

abbrev Section.finding (e : Section) := ∀ inside, ImproperHandlingOfFileNamesThatIdentifyVirtualResources (e.model inside) ()

instance (e : Section) : Decidable e.finding := by
  apply decidable_of_iff (e.present = true ∧ e.directory = true ∧ e.listed = false ∧ e.published ≠ e.expected)
  exact ⟨fun h inside => (e.failure_iff inside).mpr h, fun h => (e.failure_iff true).mp (h true)⟩

instance (e : Section) (inside : Bool) : Decidable (IncorrectlyResolvedReference (e.model inside).reference ()) :=
  decidable_of_iff _ (e.parent_iff inside).symm

def omitted : Section := ⟨"folio/",true,true,false,none,some "folio/",false⟩
def extra : Section := ⟨"folio/",true,true,false,some "folio/",none,true⟩

end CWE.VirtualFileName
