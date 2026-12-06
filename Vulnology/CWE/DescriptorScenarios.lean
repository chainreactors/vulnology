import Vulnology.CWE.DescriptorRuntime

/-! Closed actual programs, not pre-populated descriptor states. The host
supplies independent file/open authority, resource facts and occurrence-phase
trust/intent. Empty process payloads are explicit original inputs; unknown
visibility/keys are not replaced and are irrelevant to these zero-element
invocations. No example claims a host OS frontend or registered coverage. -/
namespace CWE.DescriptorExamples
open DescriptorRuntime

def parent : Process := ⟨0,1,10⟩
def child : Process := ⟨1,1,11⟩
def store : FileInformationRuntime.Store :=
  [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [42]⟩]
def key : ResourceKey := ⟨[10],1⟩
def filePolicy : FileInformationRuntime.Policy where
  routes := [([], .direct),([10],.direct)]
  capabilities := [((0,[10],.open),true),((0,[10],.read),true),
    ((1,[10],.open),false),((1,[10],.read),false)]
  writable := [([10],true)]
  sensitivity := []
  informationAuthorization := []
  containerAuthorization := []
  intendedSourceAccess := []
  handlers := [([10],.raw)]
  documentRoot := some none
def processInput : ProcessInformationRuntime.Request :=
  ⟨0,some [parent,child],some [],some [],some [],none,none,some []⟩
def context : DescriptorRuntime.Context where
  files := filePolicy
  writeAuthority := some [((0,[10]),true),((1,[10]),false)]
  resources := some [(key,⟨true,true⟩)]
  phases := some [((1,.forked),⟨true,false⟩),((1,.executed),⟨false,true⟩)]
  authority := some [((1,.forked,key,.read),true),((1,.executed,key,.read),false),
    ((1,.forked,key,.write),true),((1,.executed,key,.write),false)]
def request (commands : List Input) : Request :=
  ⟨100,processInput,some store,some context,some commands⟩
def opened (mode : Mode) (fork exec : Bool) : Input :=
  .open 0 [10] 7 (some mode) (some ⟨fork,exec⟩)
def launch : List Input := [.forkChild 0 1,.execChild 1]

def leakRequest : Request := request (opened .read false false :: launch)
def repairedRequest : Request := request (opened .read false true :: launch ++ [.read 0 7])
def readRequest : Request := request (opened .read false false :: launch ++ [.read 1 7,.read 0 7])
def writeRequest : Request := request (opened .write false false :: launch ++
  [.write 1 7 (.data [99]),.open 0 [10] 8 (some .read) (some ⟨false,false⟩),.read 0 8])
def forkClosedRequest : Request := request (opened .read true false :: launch ++ [.read 0 7])

/-- At fork, CLOEXEC does not close the descriptor. The child is already
outside the product in this scenario, so the fork occurrence is exposed. -/
def outsideForkContext : DescriptorRuntime.Context := {context with
  phases := some [((1,.forked),⟨false,true⟩),((1,.executed),⟨false,true⟩)]
  authority := some [((1,.forked,key,.read),false),((1,.executed,key,.read),false),
    ((1,.forked,key,.write),false),((1,.executed,key,.write),false)]}
def outsideForkRequest : Request := {repairedRequest with context := some outsideForkContext}
def explicitlyClosedRequest : Request := request
  [opened .read false false,.close 0 7,.forkChild 0 1,.execChild 1]
def readModeWriteRequest : Request := request
  [opened .read false false,.forkChild 0 1,.execChild 1,.write 1 7 (.data [99]),.read 0 7]
def unknownFlagsRequest : Request := request
  [.open 0 [10] 7 (some .read) none,.read 0 7]
def unknownAuthorityRequest : Request := {leakRequest with context := some {context with authority := none}}
def unknownResourcesRequest : Request := {leakRequest with context := some {context with resources := none}}
def unknownPhaseRequest : Request := {leakRequest with context := some {context with phases := some []}}
def duplicateAuthorityRequest : Request := {leakRequest with context := some {context with
  authority := some [((1,.forked,key,.read),true),((1,.forked,key,.read),false)]}}
def contradictoryPrivateRequest : Request := {leakRequest with context := some {context with
  -- Executed is a known non-product phase even though only fork is requested.
  authority := some [((1,.forked,key,.read),true),((1,.executed,key,.read),true)]}}
def missingOriginRequest : Request := request [.execChild 1,.read 0 7]
def sameProcessRequest : Request := request [.forkChild 0 0,.execChild 0]
def reuseRequest : Request := request
  [opened .read false false,.close 0 7,opened .read false false,.read 0 7]
def unlinkRequest : Request := request
  [opened .read false false,.unsupported .unlink,.forkChild 0 1]
def deniedWriteOpenRequest : Request := {request [opened .write false false] with
  context := some {context with writeAuthority := some [((0,[10]),false)]}}
def partialRequest : Request := request
  [opened .read false false,.forkChild 0 1,.execChild 1,.read 1 99,.write 1 7 (.data [99])]

def childLiveRequest : Request := request
  [opened .read false false, .forkChild 0 1, .close 0 7, .read 1 7]
def execClosedReadRequest : Request := request
  [opened .read false true, .forkChild 0 1, .execChild 1, .read 1 7]
def releaseWindowRequest : Request := request
  [opened .read false false, .read 0 7, .open 0 [10] 8 (some .read) (some ⟨false, false⟩), .close 0 7]

end CWE.DescriptorExamples

/-! Evidence combinators compose equations for complete canonical commands.
They expose neither an alternative dispatcher nor a shortened machine model. -/
namespace CWE.DescriptorReplayEvidence
open DescriptorRuntime

def framedSuccess (before : Machine) (input : Input) (index : Nat) (after : Machine) : Machine :=
  {after with
    frames := after.frames ++ [⟨index,input,before.version,after.version,none⟩]
    trace := after.trace ++ [.completed index input.kind]}
def framedFailure (before : Machine) (input : Input) (index : Nat) (reason : Failure)
    (after : Machine) : Machine :=
  fail {after with frames := after.frames ++ [⟨index,input,before.version,after.version,some reason⟩]} index reason

theorem runIndexed_success (processContext : ProcessInformationRuntime.ProcessContext) (context : DescriptorRuntime.Context)
    (input : Input) (index : Nat) (rest : List (Input × Nat)) (before after : Machine)
    (healthy : before.failure = none)
    (actual : dispatch processContext context index input {before with
      pending := rest.map Prod.fst,trace := before.trace ++ [.started index input.kind]} = .ok () after) :
    runIndexed processContext context ((input,index) :: rest) before =
      runIndexed processContext context rest (framedSuccess before input index after) := by
  simp only [healthy] at actual
  simp only [runIndexed,healthy,actual,framedSuccess]

theorem runIndexed_failure (processContext : ProcessInformationRuntime.ProcessContext) (context : DescriptorRuntime.Context)
    (input : Input) (index : Nat) (rest : List (Input × Nat)) (before after : Machine) (reason : Failure)
    (healthy : before.failure = none)
    (actual : dispatch processContext context index input {before with
      pending := rest.map Prod.fst,trace := before.trace ++ [.started index input.kind]} = .error reason after) :
    runIndexed processContext context ((input,index) :: rest) before =
      framedFailure before input index reason after := by
  simp only [healthy] at actual
  simp only [runIndexed,healthy,actual,framedFailure]

def certifiedRun (request : Request) (result : Evaluation) (verified : evaluate request = result) : ActualRun :=
  ⟨request,[],(result,[⟨request.occurrence,summarize result⟩]),by
    change (evaluate request,([⟨request.occurrence,summarize (evaluate request)⟩] : List Audit)) = _
    rw [verified]⟩

end CWE.DescriptorReplayEvidence
