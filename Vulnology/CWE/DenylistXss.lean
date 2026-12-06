import Vulnology.Mod.InputListProtection
import Vulnology.CWE.PageCaption

namespace CWE.DenylistXSS

/-- The list decision and the page generated from the same input. `defends`
records that this denylist is the protection relied on against XSS here. -/
structure Chain (I K W M U : Type) where
  list : InputListProtection I K
  page : WebPageGeneration I W M U
  defends : I → Prop

variable {I K W M U : Type}

def Chain.admits (c : Chain I K W M U) (i : I) : Prop :=
  ∀ w, c.page.elements.flow.produced i w → c.list.validation.site.check i = some true

end CWE.DenylistXSS

namespace CWE
open DenylistXSS

variable {I K W M U : Type}

abbrev IncompleteDenylistToCrossSiteScripting (c : Chain I K W M U) (i : I) : Prop :=
  c.defends i ∧ IncompleteDenylist c.list i ∧ c.admits i ∧ ImproperNeutralizationDuringWebPageGeneration c.page i

namespace DenylistXSS

theorem to_184 {c : Chain I K W M U} {i : I} (h : IncompleteDenylistToCrossSiteScripting c i) :
    IncompleteDenylist c.list i := h.2.1

theorem to_79 {c : Chain I K W M U} {i : I} (h : IncompleteDenylistToCrossSiteScripting c i) :
    ImproperNeutralizationDuringWebPageGeneration c.page i := h.2.2.2

theorem accepted_unsafe {c : Chain I K W M U} {i : I} (h : IncompleteDenylistToCrossSiteScripting c i) :
    ImproperInputValidation c.list.validation i := by
  obtain ⟨_,deny,admits,_,_,_,_,w,_,⟨made,_⟩,_⟩ := h
  exact incompleteDenylist_with_acceptance_implies_improperInputValidation deny (admits w made)

structure Sample where
  defends : Bool
  deny : Bool
  listed : Bool
  safe : Bool
  relies : Bool
  accepted : Bool
  caption : WebPageGeneration.Caption

def Sample.chain (s : Sample) : Chain Unit Nat String WebPageGeneration.Role String where
  list := {
    validation := ⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some s.accepted⟩,fun _ => s.safe = true⟩
    project _ := if s.listed then 1 else 2
    entries := [1]
    mode := if s.deny then .deny else .allow
    reliesOnList _ := s.relies = true }
  page := s.caption.model
  defends _ := s.defends = true

abbrev Sample.finding (s : Sample) := IncompleteDenylistToCrossSiteScripting s.chain ()

theorem Sample.admits_iff (s : Sample) : s.chain.admits () ↔ s.accepted = true := by
  constructor
  · intro h
    simpa [Sample.chain] using h s.caption.generated rfl
  · intro h _ _
    simp [Sample.chain, h]

theorem Sample.incomplete_iff (s : Sample) : IncompleteDenylist s.chain.list () ↔
    s.relies = true ∧ s.deny = true ∧ s.listed = false ∧ s.safe = false := by
  obtain ⟨_,deny,listed,safe,relies,_,_⟩ := s
  cases deny <;> cases listed <;> cases safe <;> cases relies <;>
    simp [IncompleteDenylist, InputListProtection.Applies, InputListProtection.Listed, InputValidation.Applies,
      Sample.chain]

theorem Sample.finding_iff (s : Sample) : s.finding ↔ s.defends = true ∧
    (s.relies = true ∧ s.deny = true ∧ s.listed = false ∧ s.safe = false) ∧ s.accepted = true ∧ s.caption.violation := by
  simp only [Sample.finding, IncompleteDenylistToCrossSiteScripting, s.incomplete_iff, s.admits_iff]
  exact Iff.rfl

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def escaped : Sample := ⟨true,true,false,false,true,true,⟨"page","page","writer","reader",.text⟩⟩

def active : Sample := { escaped with caption := { escaped.caption with role := .activeContent } }

theorem escaped_boundary : IncompleteDenylist escaped.chain.list () ∧ ¬ escaped.finding :=
  ⟨(Sample.incomplete_iff _).2 ⟨rfl,rfl,rfl,rfl⟩,by decide⟩

theorem active_chain : active.finding ∧ ImproperInputValidation active.chain.list.validation () :=
  ⟨by decide,accepted_unsafe (by decide)⟩

end DenylistXSS
end CWE
