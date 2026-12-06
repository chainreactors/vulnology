import Vulnology.Mod.TemporaryPermissionsAdmission

/-! Finite source execution requests. Expected results live in separately checked
stage equations; these definitions make no claim of successful execution. -/
namespace CWE.TemporaryFileExecution.AdmissionExamples

open TemporaryPermissions

def allRights : Rights := ⟨true, true, true⟩
def readRights : Rights := ⟨true, false, false⟩
def readSearch : Rights := ⟨true, false, true⟩
def searchRights : Rights := ⟨false, false, true⟩
def noRights : Rights := ⟨false, false, false⟩
def readWrite : Rights := ⟨true, true, false⟩
def writeMask : Rights := ⟨false, true, false⟩
def mode0600 : Mode := ⟨readWrite, noRights, noRights⟩
def mode0666 : Mode := ⟨readWrite, readWrite, readWrite⟩
def mask0022 : Mode := ⟨noRights, writeMask, writeMask⟩
def root : FileInformationRuntime.Node := ⟨0, none, 0, .directory⟩
def directory : FileInformationRuntime.Node := ⟨1, some 0, 10, .directory⟩
def initialStore : FileInformationRuntime.Store := [root, directory]
def file : FileInformationRuntime.Node := ⟨2, some 1, 20, .data [99]⟩
def control (other : Rights) : TemporaryPermissionsRuntime.NodeControl :=
  ⟨some .modeBits, some ⟨allRights, other, other⟩, some 0, some 0⟩
def environment (parentRights : Rights) (nameIntent : Bool) : Environment :=
  { routes := [([], .direct), ([10], .direct), ([10, 20], .direct)]
    controls := [(0, control allRights), (1, control parentRights)]
    memberships := [((1, 0), false)]
    fileIntent := [((1, 2, .read), false), ((1, 2, .write), false)]
    exposureIntent := [((1, 2, .existence), nameIntent), ((1, 2, .access .read), false),
      ((0, 2, .existence), true), ((0, 2, .access .read), true)] }
def creation (mode : Mode) : Creation :=
  ⟨[10], 20, 2, [99], some 0, some .modeBits, some (.explicit mode), none, some mask0022⟩
def commands (mode : Mode) : List Command :=
  [.create (creation mode), .open [10, 20] 5 .fileRead, .read 5,
   .open [10] 6 .directoryList, .list 6]
def request (policy : Environment) (program : List Command) : Request :=
  ⟨70, some initialStore, some policy, some 0, some 0, some 1, program⟩
def privateLegal : Request := request (environment noRights false) (commands mode0600)
def publicForbidden : Request := request (environment readSearch false) (commands mode0600)
def publicApproved : Request := request (environment readSearch true) (commands mode0600)
def safe (input : Request) : Result :=
  canonicalEvaluate .requireIntendedTemporaryAuthority input
def attempts (result : Result) : List CommandKind :=
  result.frames.filterMap fun frame => match frame.effect with
    | .attempt kind => some kind
    | _ => none
def actualReads (result : Result) : List (OperationOrigin × Nat × List Nat) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .read origin observation => some (origin, observation.permission.actor, observation.artifact.values)
    | _ => none
def actualListings (result : Result) : List (OperationOrigin × Nat × List Nat) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .listed origin observation => some (origin, observation.permission.actor, observation.artifact.values)
    | _ => none







def grantedFileForbiddenRead : Request := request
  {(environment searchRights false) with fileIntent := [((1, 2, .read), true)]}
  (commands mode0666)





def aliased : Request := request
  {(environment noRights false) with routes := (environment noRights false).routes ++
    [([90], .alias [10]), ([91], .alias [10, 20])]}
  [.create {(creation mode0600) with directory := [90]}, .open [91] 5 .fileRead, .read 5,
   .open [10, 20] 7 .fileRead, .read 7]


def secondDirectory : FileInformationRuntime.Node := ⟨4, some 0, 40, .directory⟩
def laterPolicy : Environment :=
  {(environment noRights false) with
    routes := (environment noRights false).routes ++ [([40], .direct), ([40, 30], .direct)]
    controls := (environment noRights false).controls ++ [(4, control readSearch)]
    exposureIntent := (environment noRights false).exposureIntent ++ [((1, 3, .existence), false)]}
def partialRequest : Request :=
  {(request laterPolicy
    [.create (creation mode0600), .open [10, 20] 5 .fileRead, .read 5,
     .create {(creation mode0600) with directory := [40], name := 30, id := 3},
     .open [40, 30] 7 .fileRead]) with store := some (initialStore ++ [secondDirectory])}






def privateAncestorGrant : Request := request (environment noRights false) (commands mode0666)
def parentReadWithoutSearch : Request := request (environment readRights false) (commands mode0600)
def unknownExposure : Request := request {(environment readSearch false) with exposureIntent := []}
  (commands mode0600)
def duplicatePlannedFileIntent : Request := request {(environment noRights false) with fileIntent :=
  [((1, 2, .read), true), ((1, 2, .read), true)]} (commands mode0666)
def laterUnknownExposure : Request := request {(environment readSearch true) with exposureIntent :=
  [((1, 2, .existence), true)]} (commands mode0600)
def sourceIsObserver : Request := {privateLegal with actor := some 1}
def reusedHandle : Request := {privateLegal with commands :=
  [.create (creation mode0600), .open [10, 20] 5 .fileRead,
   .open [10, 20] 5 .fileRead, .read 5]}

end CWE.TemporaryFileExecution.AdmissionExamples
