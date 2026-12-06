import Vulnology.CWE.SoftwareResourceParents

namespace VulnologyTests.Proofs.SoftwareResourceParents

theorem case_775_to_404_boundary : (
open CWE CWE.SoftwareResourceParents in ImproperResourceRelease unopenedHandleManagement.release () () ∧ ¬ MissingHandleRelease unopenedHandleManagement () ()
) :=
CWE.SoftwareResourceParents.improperRelease_without_handleLeak_boundary

theorem case_299_to_404_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Occurrence Certificate Resource Moment : Type} {m : CertificateRevocation Occurrence Certificate} {r : ResourceRelease Resource Moment} {occurrence : Occurrence} {resource : Resource} {observed : Moment} (child : ImproperCertificateRevocation m occurrence) (inScope : r.history.inScope resource observed) (releaseDue : r.releaseDue resource observed) (notReleased : ¬ m.validation.validation.Correct occurrence → ¬ ∃ released, r.history.AtOrBefore released observed ∧ r.history.released resource released ∧ r.correctRelease resource released), ImproperResourceRelease r resource observed
) :=
@CWE.SoftwareResourceParents.certificateRevocation_implies_improperResourceRelease

theorem case_299_to_404_boundary : (
open CWE CWE.SoftwareResourceParents in ImproperResourceRelease unitUnfinishedRelease () () ∧ ¬ ImproperCertificateRevocation goodRevocation ()
) :=
CWE.SoftwareResourceParents.improperRelease_without_revocationFailure_boundary

theorem case_415_to_672_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Allocation Moment Address : Type} {m : MemoryManagement Allocation Moment Address} {allocation : Allocation} {second : Moment} (child : DoubleFree m allocation second) (firstReleases : ∀ first address, m.freeCall allocation first address → m.release.history.released allocation first) (secondOperates : ∀ address, m.freeCall allocation second address → m.release.history.operates allocation second), OperationAfterRelease m.release.history allocation second
) :=
@CWE.SoftwareResourceParents.doubleFree_implies_operationAfterRelease

theorem case_415_to_672_boundary : (
open CWE CWE.SoftwareResourceParents in OperationAfterRelease expiredOpMemory.release.history () 2 ∧ ¬ DoubleFree expiredOpMemory () 2
) :=
CWE.SoftwareResourceParents.operationAfterRelease_without_doubleFree_boundary

theorem case_416_to_672_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Allocation Moment Address : Type} {m : MemoryManagement Allocation Moment Address} {allocation : Allocation} {current : Moment} (child : UseAfterFree m allocation current) (binding : ∀ address, m.references allocation current address → m.release.history.operates allocation current), OperationAfterRelease m.release.history allocation current
) :=
@CWE.SoftwareResourceParents.useAfterFree_implies_operationAfterRelease

theorem case_416_to_672_boundary : (
open CWE CWE.SoftwareResourceParents in OperationAfterRelease expiredOpMemory.release.history () 2 ∧ ¬ UseAfterFree expiredOpMemory () 2
) :=
CWE.SoftwareResourceParents.operationAfterRelease_without_useAfterFree_boundary

theorem case_514_to_1229_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Run Fact Actor View Path S E R G A U : Type} {m : Channel.Use Run Fact Actor View Path} {e : EmergentResource.Model S E R G A U} {before : S} {event : E} {after : S} (child : CovertChannel m) (bridge : ∀ p sender receiver a b, m.Transfer p sender receiver a b → CreationOfEmergentResource e before event after), CreationOfEmergentResource e before event after
) :=
@CWE.SoftwareResourceParents.covertChannel_implies_emergentResource

theorem case_514_to_1229_boundary : (
open CWE CWE.SoftwareResourceParents in CreationOfEmergentResource unitEmergentModel false () true ∧ ¬ CovertChannel noCovertChannel
) :=
CWE.SoftwareResourceParents.emergentResource_without_covertChannel_boundary

theorem case_532_to_200_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Occurrence Artifact Information Actor : Type} {ins : InformationInsertion Occurrence Artifact Information} {exp : InformationExposure Occurrence Artifact Information Actor} {occurrence : Occurrence} (sameContent : exp.content = ins.content) (child : SensitiveInformationInLog ins occurrence) (reachable : ∀ artifact information, ins.content.SensitiveAt occurrence artifact information → ins.writtenLog occurrence artifact → ∃ actor, exp.obtainable occurrence artifact actor information ∧ exp.authorization actor information = some false), ExposureOfSensitiveInformation exp occurrence
) :=
@CWE.SoftwareResourceParents.sensitiveLog_implies_informationExposure

theorem case_532_to_200_boundary : (
open CWE CWE.SoftwareResourceParents in ExposureOfSensitiveInformation unitExposure () ∧ ¬ SensitiveInformationInLog nonLogInsertion ()
) :=
CWE.SoftwareResourceParents.informationExposure_without_log_boundary

theorem case_617_to_705_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Context Input State Event Site Run Task Condition Location : Type} {m : AssertionExecution Context Input State Event Site} {c : ControlResume.Model Run Task Condition Location} {context : Context} {run : Run} (child : ReachableAssertion m context) (bridge : ∀ input before event after site, m.inScope context → m.attackerCanSupply context input → m.assertionFailed context input before event after site → (m.applicationExit before after ∨ m.moreSevereThanNecessary context input site before after) → IncorrectControlFlowScoping c run), IncorrectControlFlowScoping c run
) :=
@CWE.SoftwareResourceParents.reachableAssertion_implies_controlFlowScoping

theorem case_617_to_705_boundary : (
open CWE CWE.SoftwareResourceParents in IncorrectControlFlowScoping unitBadResume () ∧ ¬ ReachableAssertion noAssertionFail ()
) :=
CWE.SoftwareResourceParents.controlFlowScoping_without_assertion_boundary

theorem case_617_to_670_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Context Input State Event Site Request Behavior Path : Type} {m : AssertionExecution Context Input State Event Site} {c : ControlFlowImplementation Request Behavior Path} {context : Context} (child : ReachableAssertion m context) (bridge : ∀ input before event after site, m.inScope context → m.attackerCanSupply context input → m.assertionFailed context input before event after site → (m.applicationExit before after ∨ m.moreSevereThanNecessary context input site before after) → AlwaysIncorrectControlFlowImplementation c), AlwaysIncorrectControlFlowImplementation c
) :=
@CWE.SoftwareResourceParents.reachableAssertion_implies_alwaysIncorrectControlFlow

theorem case_617_to_670_boundary : (
open CWE CWE.SoftwareResourceParents in AlwaysIncorrectControlFlowImplementation unitBadControlFlow ∧ ¬ ReachableAssertion noAssertionFail ()
) :=
CWE.SoftwareResourceParents.alwaysIncorrectControlFlow_without_assertion_boundary

theorem case_763_to_404_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {Resource Moment Pointer Allocator Deallocator Attempt : Type} {m : MemoryRelease Resource Moment Pointer Allocator Deallocator Attempt} {r : ResourceRelease Resource Moment} {original : Moment} {attempt : Attempt} (sameHistory : r.history = m.history) (child : InvalidMemoryRelease m original attempt) (bridge : ∀ resource allocator current pointer deallocator, m.Bound original attempt resource allocator current pointer deallocator → ¬ m.contract resource original allocator attempt pointer deallocator → r.releaseDue resource current ∧ ¬ ∃ released, r.history.AtOrBefore released current ∧ r.history.released resource released ∧ r.correctRelease resource released), ∃ resource current, ImproperResourceRelease r resource current
) :=
@CWE.SoftwareResourceParents.invalidMemoryRelease_implies_improperResourceRelease

theorem case_763_to_404_boundary : (
open CWE CWE.SoftwareResourceParents in ImproperResourceRelease unitUnfinishedRelease () () ∧ ¬ InvalidMemoryRelease noMemoryReleaseAttempt () ()
) :=
CWE.SoftwareResourceParents.improperRelease_without_invalidMemoryRelease_boundary

theorem case_770_to_665_transfer : (
open CWE CWE.SoftwareResourceParents in ∀ {State Event Resource Actor Site Dimension Candidate Moment : Type} {m : AllocationRestriction State Event Resource Actor Site Dimension Candidate} {init : ResourceInitialization Resource Moment} (child : AllocationWithoutIntendedLimits m) (bridge : ∀ before event after resource actor site dimension bound, m.control.allocation before event after resource → m.allocatesFor before event after resource actor site → m.control.limited resource → m.reusable resource → m.control.protocol.inScope after resource → m.required site actor resource dimension bound → ¬ EffectiveAppliedRestriction m before event after site actor resource dimension bound → ∃ moment, ImproperInitialization init resource moment), ∃ resource moment, ImproperInitialization init resource moment
) :=
@CWE.SoftwareResourceParents.allocationWithoutLimits_implies_improperInitialization

theorem case_770_to_665_boundary : (
open CWE CWE.SoftwareResourceParents in ImproperInitialization unitBadInit () () ∧ ¬ AllocationWithoutIntendedLimits noLimitAllocation
) :=
CWE.SoftwareResourceParents.improperInit_without_unlimitedAllocation_boundary

end VulnologyTests.Proofs.SoftwareResourceParents
