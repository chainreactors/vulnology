import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.Mod.ExceptionalHandling

namespace CWE.HandlingStandard

structure Inspection (Site Standard Method : Type) where
  complete : Prop
  handles : Site → Prop
  installed : Site → Option Method
  approved : Standard → Prop
  permits : Standard → Site → Method → Prop

def Inspection.code (inspection : Inspection Site Standard Method) : CodeErrorHandling Unit Standard where
  inScope _ := True
  complete _ := inspection.complete
  hasHandlingSites _ := ∃ site, inspection.handles site
  approved _ := inspection.approved
  usedThroughout _ standard := ∀ site, inspection.handles site →
    ∃ method, inspection.installed site = some method ∧ inspection.permits standard site method

structure Receipt (Condition Method Reply : Type) where
  condition : Condition
  handler : Method
  reply : Reply

def observation (inspection : Inspection Site Standard Method) (standard : Standard)
    (receipts : Site → Option (Receipt Condition Method Reply)) (unusual : Site → Condition → Prop) :
    ExceptionalConditionHandling Site Condition (Method × Reply) where
  inScope := inspection.handles
  reached site := ∃ receipt, receipts site = some receipt
  unusual := unusual
  holds site condition := ∃ receipt, receipts site = some receipt ∧ receipt.condition = condition
  responded site condition response := ∃ receipt, receipts site = some receipt ∧
    receipt.condition = condition ∧ response = some (receipt.handler, receipt.reply)
  intended site _ response := ∃ method reply, response = some (method, reply) ∧ inspection.permits standard site method

theorem missingStandardAtObservedHandler :
    ∀ {Site Standard Method Condition Reply : Type} {inspection : Inspection Site Standard Method}
      {standard : Standard} {site : Site} {receipts : Site → Option (Receipt Condition Method Reply)}
      {unusual : Site → Condition → Prop} {receipt : Receipt Condition Method Reply},
    MissingStandardizedErrorHandling inspection.code () →
    inspection.approved standard → inspection.handles site →
    (∀ other, other ≠ site → inspection.handles other →
      ∃ method, inspection.installed other = some method ∧ inspection.permits standard other method) →
    receipts site = some receipt → inspection.installed site = some receipt.handler →
    unusual site receipt.condition →
    ImproperExceptionalConditionHandling (observation inspection standard receipts unusual) site := by
  intro Site Standard Method Condition Reply inspection standard site receipts unusual receipt
    missing approved member otherSites recorded sameHandler exceptional
  obtain ⟨_, _, _, absent⟩ := missing
  refine ⟨member, ⟨receipt, recorded⟩, receipt.condition, some (receipt.handler, receipt.reply),
    exceptional, ⟨receipt, recorded, rfl⟩, ⟨receipt, recorded, rfl, rfl⟩, ?_⟩
  rintro ⟨method, reply, sameResponse, permitted⟩
  cases sameResponse
  apply absent
  refine ⟨standard, approved, ?_⟩
  intro candidate handled
  by_cases sameSite : candidate = site
  · subst candidate
    exact ⟨receipt.handler, sameHandler, permitted⟩
  · exact otherSites candidate sameSite handled

namespace Examples

def inspection : Inspection Bool Unit Bool where
  complete := True
  handles _ := True
  installed site := some site
  approved _ := True
  permits _ _ method := method = true

theorem inconsistent : MissingStandardizedErrorHandling inspection.code () := by
  refine ⟨trivial, trivial, ⟨false, trivial⟩, ?_⟩
  rintro ⟨standard, _, throughout⟩
  obtain ⟨method, selected, allowed⟩ := throughout false trivial
  change some false = some method at selected
  cases selected
  cases allowed

abbrev entry (handler : Bool) : Receipt Unit Bool Nat := ⟨(), handler, 7⟩

def actual (selected : Bool) (handler : Bool) (site : Bool) : Option (Receipt Unit Bool Nat) :=
  if site = selected then some (entry handler) else none

def handling (receipts : Bool → Option (Receipt Unit Bool Nat)) :=
  observation inspection () receipts (fun _ _ => True)

theorem recordedNonstandardHandler : ImproperExceptionalConditionHandling (handling (actual false false)) false := by
  apply missingStandardAtObservedHandler (receipt := entry false) inconsistent trivial trivial
  · intro other different _
    cases other with
    | false => exact False.elim (different rfl)
    | true => exact ⟨true, rfl, rfl⟩
  · rfl
  · rfl
  · trivial

theorem observedPermittedHandler {receipts : Bool → Option (Receipt Unit Bool Nat)} {site : Bool}
    (recorded : receipts site = some (entry true)) : ¬ ImproperExceptionalConditionHandling (handling receipts) site := by
  apply correctResponses_exclude_exceptionalHandlingFailure
  rintro condition response _ ⟨receipt, same, _, result⟩
  rw [recorded] at same
  cases same
  exact ⟨true, 7, result, rfl⟩

end Examples
end CWE.HandlingStandard
