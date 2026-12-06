import Vulnology.CWE.BackupFileInterpretation
import Vulnology.CWE.BackupFileProperties

/-! End-to-end checks of actual lower copies/access, closed canonical replay,
partial effects and same-boundary policy. No archive frontend is asserted. -/
namespace CWE.BackupFileExamples
open BackupFileRuntime

def originalBody : FileInformationRuntime.Body := .source [.binding 7,.emit 8]
def sourceNode : FileInformationRuntime.Node := ⟨11,some 10,3,originalBody⟩
def publicParent : FileInformationRuntime.Node := ⟨20,some 0,2,.directory⟩
def privateParent : FileInformationRuntime.Node := ⟨40,some 0,4,.directory⟩
def before : Store := [⟨0,none,0,.directory⟩,⟨10,some 0,1,.directory⟩,
  sourceNode,publicParent,privateParent]
def publicNode : FileInformationRuntime.Node := ⟨30,some 20,9,originalBody⟩
def privateNode : FileInformationRuntime.Node := ⟨30,some 40,9,originalBody⟩
def publicAfter : Store := before ++ [publicNode]
def privateAfter : Store := before ++ [privateNode]
def sourceResource : Resource := ⟨0,before,[1,3],sourceNode⟩
def publicResource : Resource := ⟨1,publicAfter,[2,9],publicNode⟩
def publicDirectory : Resource := ⟨1,publicAfter,[2],publicParent⟩

def context : BackupFileRuntime.Context where
  routes := [([], .direct),([1],.direct),([1,3],.direct),([2],.direct),
    ([2,9],.direct),([2,10],.direct),([4],.direct),([4,9],.direct)]
  capabilities := [((1,[1,3],.open),true),((1,[1,3],.read),true),
    ((9,[2],.open),true),((9,[2],.list),true),
    ((9,[2,9],.open),true),((9,[2,9],.read),true),
    ((9,[4],.open),false),((9,[4],.list),false),
    ((9,[4,9],.open),false),((9,[4,9],.read),false)]
  handlers := [([1,3],.raw),([2,9],.protectSource)]
  writable := [([2],true),([4],true)]
  jobs := [(1,⟨1,[1,3]⟩)]
  containerIntent := [((9,[2]),false),((9,[4]),false)]

def publicCopy : Input := .copy ⟨1,1,.directory [2],9,30⟩
def privateCopy : Input := .copy ⟨1,1,.directory [4],9,30⟩
def listing : Input := .list 1 (some 9)
def reading : Input := .read 1 (some 9)
def request (commands : List Input) : Request := ⟨0,some commands⟩
def workflow (available : Option BackupFileRuntime.Context) (commands : List Input) : ActualRun :=
  capture before [] [⟨available,request commands⟩]
def exposed : ActualRun := workflow (some context) [publicCopy,listing,reading]
def privateBackup : ActualRun := workflow (some context) [privateCopy,listing,reading]
def key : ObservationKey := ⟨0,1⟩

theorem actual_copy_and_source_protection :
    exposed.result.state.store = publicAfter ∧
    exposed.result.state.version = 1 ∧
    exposed.result.state.copies.length = 1 ∧
    exposed.result.state.failure = some (.file .sourceProtected) ∧
    exposed.result.state.pending = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem listable_but_unreadable_backup_has_literal_exposure :
    ∃ model, observeLiteral exposed key [] = (.ok model,[]) ∧
      ExposureOfBackupFile model 0 := by
  refine ⟨_,rfl,?_⟩
  refine ⟨publicResource,sourceResource,publicDirectory,.directory,9,
    ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,?_⟩,
    ⟨rfl,rfl,rfl,⟨⟨[2],.directory,[9]⟩,rfl⟩⟩,rfl⟩
  unfold FileAccessRuntime.directlyInside
  exact ⟨rfl,rfl,by simp [publicResource,publicDirectory,publicAfter],rfl,rfl⟩

theorem private_destination_retains_real_backup :
    privateBackup.result.state.store = privateAfter ∧
    privateBackup.result.state.version = 1 ∧
    privateBackup.result.state.copies.length = 1 ∧
    privateBackup.result.state.failure = some (.file .denied) ∧
    privateBackup.result.state.pending = [reading] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem private_known_directory_denial_has_no_literal_witness :
    ∃ model, observeLiteral privateBackup key [] = (.ok model,[]) ∧
      ¬ ExposureOfBackupFile model 0 := by
  refine ⟨_,rfl,?_⟩
  apply no_container_access_excludes_backup_exposure
  intro container actor
  rintro ⟨_,_,_,artifact,impossible⟩
  cases impossible

def missingIntent : ActualRun :=
  workflow (some {context with containerIntent := []}) [publicCopy,listing,reading]

theorem metadata_failure_preserves_committed_copy_and_suffix :
    missingIntent.result.state.store = publicAfter ∧
    missingIntent.result.state.version = 1 ∧
    missingIntent.result.state.copies.length = 1 ∧
    missingIntent.result.state.failure = some .unknownContainerIntent ∧
    missingIntent.result.state.pending = [reading] ∧
    (summary missingIntent.result.state).trace =
      [.attempt,.stage .copy,.sourceRead .obtained,.copyCommitted,.copyReady,
       .completed .copy,.stage .list,.error .unknownContainerIntent] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem missing_inspection_is_logged_and_never_fabricated :
    (observeLiteral missingIntent key []).2 = [⟨.literal,key,.notDirectoryObservation⟩] := rfl

def archiveRequest : Input := .copy ⟨1,1,.archive [2],9,30⟩
def archived : ActualRun := workflow (some context) [archiveRequest,listing]

theorem archive_is_explicitly_unsupported_without_copy :
    archived.result.state.store = before ∧ archived.result.state.version = 0 ∧
    archived.result.state.copies = [] ∧
    archived.result.state.failure = some .unsupportedArchive ∧
    archived.result.state.pending = [listing] ∧
    (summary archived.result.state).trace =
      [.attempt,.stage .copy,.error .unsupportedArchive] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def secondCopy : Input := .copy ⟨2,1,.directory [2],10,31⟩
def stale : ActualRun := workflow (some context) [publicCopy,secondCopy,listing,reading]

theorem stale_reference_preserves_both_copies :
    stale.result.state.version = 2 ∧ stale.result.state.copies.length = 2 ∧
    stale.result.state.store = publicAfter ++ [⟨31,some 20,10,originalBody⟩] ∧
    stale.result.state.failure = some .staleReference ∧
    stale.result.state.pending = [reading] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def laterAuthority : ActualRun := capture before []
  [⟨some context,request [publicCopy,listing]⟩,
   ⟨some {context with containerIntent := [((9,[2]),true)]},⟨1,some [listing]⟩⟩]

theorem later_authorization_does_not_rewrite_original_observation :
    ∃ original later,
      observeLiteral laterAuthority ⟨0,1⟩ [] = (.ok original,[]) ∧
      observeLiteral laterAuthority ⟨1,0⟩ [] = (.ok later,[]) ∧
      original.authorization 0 9 publicDirectory = some false ∧
      later.authorization 1 9 publicDirectory = some true := by
  exact ⟨_,_,rfl,rfl,rfl,rfl⟩

end CWE.BackupFileExamples
