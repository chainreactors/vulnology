import Vulnology.Theories.Material
import Vulnology.CWE.SphereTransfer
import Vulnology.CWE.MutableHandoffDelivery
import Vulnology.Theories.SourceInspectionRule

namespace CWE.HandoffTransfer
open MutableHandoff

/-- Assess the recipient's authority over the sender's original data on an
export, or the sender's retained authority over the imported state on an import. -/
structure Review extends Source.Approval where
  channel : Channel
  origin : Option String
  destination : Option String
  product : Option String
  object : Nat
  prior : Option Bool
  intended : Option Bool
  deriving Lean.FromJson

inductive Error where | delivery (reason : Source.Error) | missingPolicy (field : String) | unknownObject (id : Nat)
  deriving DecidableEq

structure Evidence where
  delivery : Delivery Source.Recipient Nat
  origin : String
  destination : String
  product : String
  object : Nat
  prior : Bool
  intended : Bool

def Evidence.received (e : Evidence) : Prop :=
  e.delivery.recipient.isSome = true ∧ e.object ∈ e.delivery.writable

def Evidence.model (e : Evidence) : SphereTransfer String Unit Nat Unit where
  product := e.product
  origin := e.origin
  destination := e.destination
  crossed r := r = e.object ∧ e.received
  control := {
    provided := fun delivered sphere _ r _ => sphere = e.product ∧ r = e.object ∧
      (e.prior = true ∨ (delivered = true ∧ e.delivery.Shared r))
    intended := fun _ sphere _ r _ => if sphere = e.product ∧ r = e.object then some e.intended else none
  }

def Evidence.meaning (e : Evidence) : Prop := IncorrectResourceTransferBetweenSpheres e.model

theorem Evidence.verdict (e : Evidence) : e.meaning ↔
    e.origin ≠ e.destination ∧ (e.product = e.origin ∨ e.product = e.destination) ∧
    e.received ∧ e.prior = false ∧ e.delivery.Shared e.object ∧ e.intended = false := by
  constructor
  · rintro ⟨⟨different,product⟩,g,_,r,_,⟨rfl,received⟩,absent,⟨sphere,_,prior | ⟨_,shared⟩⟩,denied⟩
    · exact (absent ⟨sphere,rfl,Or.inl prior⟩).elim
    · subst g
      have before : e.prior = false := by
        cases val : e.prior
        · rfl
        · exact (absent ⟨rfl,rfl,Or.inl val⟩).elim
      exact ⟨different,product,received,before,shared,by simpa [model] using denied⟩
  · rintro ⟨different,product,received,before,shared,denied⟩
    refine ⟨⟨different,product⟩,e.product,(),e.object,(),⟨rfl,received⟩,?_,⟨rfl,rfl,Or.inr ⟨rfl,shared⟩⟩,?_⟩
    · simp [model,before]
    · simp [model,denied]

def rule : SourceInspection.Rule Source.Report Review Error Evidence where
  inspect r src sr rr a := do
    let (d,_) ← (Source.inspectDelivery a.channel r src sr rr (some a.toApproval)).mapError Error.delivery
    let origin ← CheckedInput.require (.missingPolicy "origin") a.origin
    let dest ← CheckedInput.require (.missingPolicy "destination") a.destination
    let product ← CheckedInput.require (.missingPolicy "product") a.product
    if !(d.original.contains a.object || d.writable.contains a.object) then throw (.unknownObject a.object)
    return ⟨d,origin,dest,product,a.object,← CheckedInput.require (.missingPolicy "prior") a.prior,
      ← CheckedInput.require (.missingPolicy "intended") a.intended⟩
  meaning := Evidence.meaning
  decideMeaning e := by
    letI : Decidable e.received := by unfold Evidence.received; infer_instance
    letI : Decidable (e.delivery.Shared e.object) := by unfold Delivery.Shared; infer_instance
    exact decidable_of_iff _ e.verdict.symm

end CWE.HandoffTransfer
