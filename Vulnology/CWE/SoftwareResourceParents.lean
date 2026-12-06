import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.CertificateRevocationModel
import Vulnology.Mod.ResourceLifetime
import Vulnology.CWE.CWE672OperationAfterRelease
import Vulnology.CWE.ChannelObservation
import Vulnology.CWE.EmergentResource
import Vulnology.CWE.InformationExposure
import Vulnology.CWE.AssertionModel
import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.CWE.ControlFlowImplementation
import Vulnology.CWE.MemoryReleaseModel
import Vulnology.CWE.ResourceAllocationModel
import Vulnology.CWE.ResourceInitializationModel

/-! Parent-relation transfers and separation boundaries for resource lifecycle,
control flow, emergent resource, and logging exposure weaknesses
(CWE-299, 415, 416, 514, 532, 617, 763, 770, 775). -/
namespace CWE.SoftwareResourceParents

open CWE

abbrev unitOrder : EventOrder.Strict Unit where
  before _ _ := False
  irreflexive _ h := h
  transitive h _ := h

abbrev unitHistory : ResourceHistory Unit Unit where
  toStrict := unitOrder
  inScope _ _ := True
  acquired _ _ := False
  lifetimeEnded _ _ := False
  released _ _ := False
  expired _ _ := False
  revoked _ _ := False
  operates _ _ := False

abbrev unitUnfinishedRelease : ResourceRelease Unit Unit where
  history := unitHistory
  releaseDue _ _ := True
  correctRelease _ _ := False

/-! ### CWE-775 -> CWE-404 boundary -/

abbrev unopenedHandleManagement : HandleManagement Unit Unit where
  release := unitUnfinishedRelease
  opened _ _ := False

theorem improperRelease_without_handleLeak_boundary :
    ImproperResourceRelease unopenedHandleManagement.release () () ∧
      ¬ MissingHandleRelease unopenedHandleManagement () () := by
  refine ⟨⟨trivial, trivial, by rintro ⟨_, _, hRel, _⟩; exact hRel⟩, ?_⟩
  rintro ⟨_, _, _, hOpen⟩
  exact hOpen

/-! ### CWE-299 -> CWE-404 -/

theorem certificateRevocation_implies_improperResourceRelease
    {Occurrence Certificate Resource Moment : Type}
    {m : CertificateRevocation Occurrence Certificate}
    {r : ResourceRelease Resource Moment}
    {occurrence : Occurrence} {resource : Resource} {observed : Moment}
    (child : ImproperCertificateRevocation m occurrence)
    (inScope : r.history.inScope resource observed)
    (releaseDue : r.releaseDue resource observed)
    (notReleased : ¬ m.validation.validation.Correct occurrence →
      ¬ ∃ released, r.history.AtOrBefore released observed ∧
        r.history.released resource released ∧ r.correctRelease resource released) :
    ImproperResourceRelease r resource observed :=
  ⟨inScope, releaseDue, notReleased child.2⟩

abbrev goodRevocation : CertificateRevocation Unit Unit where
  site := {
    inScope _ := True
    received _ := True
    mustValidate _ := True
    check _ := some true
  }
  certificate _ := ()
  status _ _ := .good
  unknownAllowed _ := False

theorem improperRelease_without_revocationFailure_boundary :
    ImproperResourceRelease unitUnfinishedRelease () () ∧
      ¬ ImproperCertificateRevocation goodRevocation () := by
  refine ⟨improperRelease_without_handleLeak_boundary.1, ?_⟩
  rintro ⟨_, hNotCorr⟩
  exact hNotCorr ⟨true, rfl, fun _ => trivial, fun _ => rfl⟩

/-! ### CWE-415 -> CWE-672 -/

theorem doubleFree_implies_operationAfterRelease
    {Allocation Moment Address : Type}
    {m : MemoryManagement Allocation Moment Address}
    {allocation : Allocation} {second : Moment}
    (child : DoubleFree m allocation second)
    (firstReleases : ∀ first address,
      m.freeCall allocation first address → m.release.history.released allocation first)
    (secondOperates : ∀ address,
      m.freeCall allocation second address → m.release.history.operates allocation second) :
    OperationAfterRelease m.release.history allocation second := by
  rcases child with ⟨hScope, _, first, _, address, _, _, hFirst, hBefore, hSecond⟩
  exact ⟨hScope, secondOperates address hSecond, first, hBefore, Or.inl (firstReleases first address hFirst)⟩

abbrev natOrder : EventOrder.Strict Nat where
  before a b := a < b
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans

abbrev expiredOpMemory : MemoryManagement Unit Nat Unit where
  release := {
    history := {
      toStrict := natOrder
      inScope _ _ := True
      acquired _ t := t = 0
      lifetimeEnded _ t := t = 1
      released _ _ := False
      expired _ t := t = 1
      revoked _ _ := False
      operates _ t := t = 2
    }
    releaseDue _ _ := False
    correctRelease _ _ := False
  }
  allocates _ t _ := t = 0
  freeCall _ _ _ := False
  references _ _ _ := False
  availableForReuse _ _ := False

theorem operationAfterRelease_without_doubleFree_boundary :
    OperationAfterRelease expiredOpMemory.release.history () 2 ∧
      ¬ DoubleFree expiredOpMemory () 2 := by
  refine ⟨⟨trivial, rfl, 1, by decide, Or.inr (Or.inl rfl)⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, hFree, _⟩
  exact hFree

/-! ### CWE-416 -> CWE-672 -/

theorem useAfterFree_implies_operationAfterRelease
    {Allocation Moment Address : Type}
    {m : MemoryManagement Allocation Moment Address}
    {allocation : Allocation} {current : Moment}
    (child : UseAfterFree m allocation current)
    (binding : ∀ address, m.references allocation current address →
      m.release.history.operates allocation current) :
    OperationAfterRelease m.release.history allocation current :=
  useAfterFree_with_operation_binding_implies_operationAfterRelease child binding

theorem operationAfterRelease_without_useAfterFree_boundary :
    OperationAfterRelease expiredOpMemory.release.history () 2 ∧
      ¬ UseAfterFree expiredOpMemory () 2 := by
  refine ⟨operationAfterRelease_without_doubleFree_boundary.1, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, hRel, _⟩
  exact hRel

/-! ### CWE-514 -> CWE-1229 -/

theorem covertChannel_implies_emergentResource
    {Run Fact Actor View Path S E R G A U : Type}
    {m : Channel.Use Run Fact Actor View Path}
    {e : EmergentResource.Model S E R G A U} {before : S} {event : E} {after : S}
    (child : CovertChannel m)
    (bridge : ∀ p sender receiver a b,
      m.Transfer p sender receiver a b →
      CreationOfEmergentResource e before event after) :
    CreationOfEmergentResource e before event after := by
  rcases child with ⟨p, sender, receiver, a, b, hTr⟩
  exact bridge p sender receiver a b hTr

abbrev unitEmergentModel : EmergentResource.Model Bool Unit Unit Unit Unit Unit where
  lifecycle := {
    step before _ after := before = false ∧ after = true
    inScope _ _ := True
    controlled _ _ := False
  }
  existsAt s _ := s = true
  formedBy before _ after origin _ := before = false ∧ after = true ∧ origin = none
  explicitlyRequested _ _ _ := some false
  designIntended _ _ := some false
  threatActor _ _ := True
  access := {
    provided _ _ _ _ _ := True
    intended _ _ _ _ _ := some false
  }

abbrev noCovertChannel : Channel.Use Unit Unit Unit Unit Unit where
  difference _ := {
    content := {
      inScope _ := True
      produced _ _ := False
      contains _ _ := False
      sensitive _ := False
    }
    observation _ _ := none
    intendedSame _ _ _ := False
    fact _ := ()
    authorization _ _ := none
  }
  intended _ _ _ _ _ := some true
  controls _ _ _ _ := False

theorem emergentResource_without_covertChannel_boundary :
    CreationOfEmergentResource unitEmergentModel false () true ∧
      ¬ CovertChannel noCovertChannel := by
  refine ⟨⟨none, (), (), (), (),
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, rfl, by decide, rfl⟩,
      rfl, trivial, ⟨trivial, rfl⟩⟩, ?_⟩
  rintro ⟨_, _, _, _, _, hInt, _⟩
  cases hInt

/-! ### CWE-532 -> CWE-200 -/

theorem sensitiveLog_implies_informationExposure
    {Occurrence Artifact Information Actor : Type}
    {ins : InformationInsertion Occurrence Artifact Information}
    {exp : InformationExposure Occurrence Artifact Information Actor}
    {occurrence : Occurrence}
    (sameContent : exp.content = ins.content)
    (child : SensitiveInformationInLog ins occurrence)
    (reachable : ∀ artifact information,
      ins.content.SensitiveAt occurrence artifact information →
      ins.writtenLog occurrence artifact →
      ∃ actor, exp.obtainable occurrence artifact actor information ∧
        exp.authorization actor information = some false) :
    ExposureOfSensitiveInformation exp occurrence := by
  rcases child with ⟨artifact, information, hSens, hLog⟩
  rcases reachable artifact information hSens hLog with ⟨actor, hObt, hUnauth⟩
  rw [← sameContent] at hSens
  exact ⟨artifact, information, actor, hSens, hObt, hUnauth⟩

abbrev unitExposure : InformationExposure Unit Unit Unit Unit where
  content := {
    inScope _ := True
    produced _ _ := True
    contains _ _ := True
    sensitive _ := True
  }
  obtainable _ _ _ _ := True
  authorization _ _ := some false

abbrev nonLogInsertion : InformationInsertion Unit Unit Unit where
  content := unitExposure.content
  generatedError _ _ := True
  writtenLog _ _ := False
  insertedDebugCode _ _ := False

theorem informationExposure_without_log_boundary :
    ExposureOfSensitiveInformation unitExposure () ∧
      ¬ SensitiveInformationInLog nonLogInsertion () := by
  refine ⟨⟨(), (), (), ⟨trivial, trivial, trivial, trivial⟩, trivial, rfl⟩, ?_⟩
  rintro ⟨_, _, _, hLog⟩
  exact hLog

/-! ### CWE-617 -> CWE-705 -/

theorem reachableAssertion_implies_controlFlowScoping
    {Context Input State Event Site Run Task Condition Location : Type}
    {m : AssertionExecution Context Input State Event Site}
    {c : ControlResume.Model Run Task Condition Location}
    {context : Context} {run : Run}
    (child : ReachableAssertion m context)
    (bridge : ∀ input before event after site,
      m.inScope context → m.attackerCanSupply context input →
      m.assertionFailed context input before event after site →
      (m.applicationExit before after ∨ m.moreSevereThanNecessary context input site before after) →
      IncorrectControlFlowScoping c run) :
    IncorrectControlFlowScoping c run := by
  rcases child with ⟨hScope, input, _, before, event, after, site, hAtt, _, _, hFail, hSev⟩
  exact bridge input before event after site hScope hAtt hFail hSev

abbrev unitBadResume : ControlResume.Model Unit Unit Unit Unit :=
  SpecifiedBehavior.observed () (ControlResume.Trigger.completed : ControlResume.Trigger Unit)
    none (fun dest => dest = some ())

abbrev noAssertionFail : AssertionExecution Unit Unit Unit Unit Unit where
  inScope _ := True
  attackerCanSupply _ _ := True
  initial _ _ := ()
  step _ _ _ _ _ := True
  assertionFailed _ _ _ _ _ _ := False
  applicationExit _ _ := False
  moreSevereThanNecessary _ _ _ _ _ := False

theorem controlFlowScoping_without_assertion_boundary :
    IncorrectControlFlowScoping unitBadResume () ∧
      ¬ ReachableAssertion noAssertionFail () := by
  refine ⟨(SpecifiedBehavior.observed_violation_iff ()
      (ControlResume.Trigger.completed : ControlResume.Trigger Unit)
      (none : Option Unit) (fun dest => dest = some ())).mpr (by decide), ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hFail, _⟩
  exact hFail

/-! ### CWE-617 -> CWE-670 -/

theorem reachableAssertion_implies_alwaysIncorrectControlFlow
    {Context Input State Event Site Request Behavior Path : Type}
    {m : AssertionExecution Context Input State Event Site}
    {c : ControlFlowImplementation Request Behavior Path}
    {context : Context}
    (child : ReachableAssertion m context)
    (bridge : ∀ input before event after site,
      m.inScope context → m.attackerCanSupply context input →
      m.assertionFailed context input before event after site →
      (m.applicationExit before after ∨ m.moreSevereThanNecessary context input site before after) →
      AlwaysIncorrectControlFlowImplementation c) :
    AlwaysIncorrectControlFlowImplementation c := by
  rcases child with ⟨hScope, input, _, before, event, after, site, hAtt, _, _, hFail, hSev⟩
  exact bridge input before event after site hScope hAtt hFail hSev

abbrev unitBadControlFlow : ControlFlowImplementation Unit Unit Unit where
  calculation := {
    inScope _ := True
    produced _ _ := True
    correct _ _ := False
    consumed _ _ _ := True
  }
  follows _ _ _ := True

theorem alwaysIncorrectControlFlow_without_assertion_boundary :
    AlwaysIncorrectControlFlowImplementation unitBadControlFlow ∧
      ¬ ReachableAssertion noAssertionFail () := by
  refine ⟨⟨(), ⟨(), (), trivial, trivial, trivial⟩, fun _ _ _ _ _ h => h⟩,
    controlFlowScoping_without_assertion_boundary.2⟩

/-! ### CWE-763 -> CWE-404 -/

theorem invalidMemoryRelease_implies_improperResourceRelease
    {Resource Moment Pointer Allocator Deallocator Attempt : Type}
    {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt}
    {r : ResourceRelease Resource Moment}
    {original : Moment} {attempt : Attempt}
    (sameHistory : r.history = m.history)
    (child : InvalidMemoryRelease m original attempt)
    (bridge : ∀ resource allocator current pointer deallocator,
      m.Bound original attempt resource allocator current pointer deallocator →
      ¬ m.contract resource original allocator attempt pointer deallocator →
      r.releaseDue resource current ∧
      ¬ ∃ released, r.history.AtOrBefore released current ∧
        r.history.released resource released ∧ r.correctRelease resource released) :
    ∃ resource current, ImproperResourceRelease r resource current := by
  rcases child with ⟨resource, allocator, current, pointer, deallocator, hBound, hNotContract⟩
  rcases bridge resource allocator current pointer deallocator hBound hNotContract with ⟨hDue, hNoCorr⟩
  refine ⟨resource, current, ?_, hDue, hNoCorr⟩
  rw [sameHistory]
  exact hBound.1

abbrev noMemoryReleaseAttempt : MemoryRelease Unit Unit Unit Unit Unit Unit where
  history := unitHistory
  origin _ _ _ := False
  invokes _ _ _ _ _ := False
  references _ _ := False
  heap _ := False
  nonHeap _ := False
  bufferStart _ _ := False
  freeRoutine _ := False
  paired _ _ := False
  contract _ _ _ _ _ _ := True

theorem improperRelease_without_invalidMemoryRelease_boundary :
    ImproperResourceRelease unitUnfinishedRelease () () ∧
      ¬ InvalidMemoryRelease noMemoryReleaseAttempt () () := by
  refine ⟨improperRelease_without_handleLeak_boundary.1, ?_⟩
  rintro ⟨_, _, _, _, _, hBound, _⟩
  exact hBound.2.1

/-! ### CWE-770 -> CWE-665 -/

theorem allocationWithoutLimits_implies_improperInitialization
    {State Event Resource Actor Site Dimension Candidate Moment : Type}
    {m : AllocationRestriction State Event Resource Actor Site Dimension Candidate}
    {init : ResourceInitialization Resource Moment}
    (child : AllocationWithoutIntendedLimits m)
    (bridge : ∀ before event after resource actor site dimension bound,
      m.control.allocation before event after resource →
      m.allocatesFor before event after resource actor site →
      m.control.limited resource → m.reusable resource →
      m.control.protocol.inScope after resource →
      m.required site actor resource dimension bound →
      ¬ EffectiveAppliedRestriction m before event after site actor resource dimension bound →
      ∃ moment, ImproperInitialization init resource moment) :
    ∃ resource moment, ImproperInitialization init resource moment := by
  rcases child with ⟨_, before, event, after, resource, actor, site, dimension, bound,
    _, _, hAlloc, hFor, hLim, hReus, hScope, hReq, hNoRestr⟩
  rcases bridge before event after resource actor site dimension bound
    hAlloc hFor hLim hReus hScope hReq hNoRestr with ⟨moment, hInit⟩
  exact ⟨resource, moment, hInit⟩

abbrev unitBadInit : ResourceInitialization Unit Unit where
  history := unitHistory
  due _ _ := True
  critical _ := True
  isVariable _ := True
  state _ _ := some .uninitialized
  violatesContract _ _ := True

abbrev noLimitAllocation : AllocationRestriction Unit Unit Unit Unit Unit Unit Unit where
  control := {
    protocol := {
      step _ _ _ := False
      inScope _ _ := True
      controlled _ _ := True
    }
    initial := ()
    limited _ := True
    allocation _ _ _ _ := False
    maintenance _ _ _ _ := False
  }
  reusable _ := True
  allocatesFor _ _ _ _ _ _ := False
  required _ _ _ _ _ := False
  supported _ _ _ _ _ := False
  quantity _ _ := 0
  applied _ _ _ _ := True
  permits _ _ _ _ _ := False

theorem improperInit_without_unlimitedAllocation_boundary :
    ImproperInitialization unitBadInit () () ∧
      ¬ AllocationWithoutIntendedLimits noLimitAllocation := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hStep, _⟩
  exact hStep

end CWE.SoftwareResourceParents
