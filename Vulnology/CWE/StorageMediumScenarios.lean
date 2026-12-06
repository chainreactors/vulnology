import VulnologyExamples.StorageMediumBoundaryExamples
import Vulnology.Mod.StorageMediumProperties

/-! Explicit closed-target programs and approved host inputs reused by semantic,
source-mapping and staged kernel checks. No unknown input gets a default. -/
namespace CWE.StorageMediumRuntimeExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def codec : Codec := ⟨StorageMediumBoundaryExamples.codec.entries ++ [(701,.clear 8)]⟩
def context : StorageMediumRuntime.Context := {
  codec := codec
  routes := StorageMediumBoundaryExamples.routes
  writable := StorageMediumBoundaryExamples.writable
  heapEnvironment := StorageMediumBoundaryExamples.heapEnvironment
  sensitivity := some [(7,true),(8,false),(0,false)]
  mechanisms := some [(.file 1,⟨50,.filesystem,some false⟩)]
  actors := some [3]
  capabilities := some [((3,.file 1,.read),false),((3,.file 1,.write),false),((3,.file 1,.erase),false)]
  intendedRead := some [((3,7),false),((3,8),true),((3,0),true)]
  intendedWrite := some [((3,.file 1),false)]
  knownKeys := none
  imageBudget := some 3 }
def base : Request := {
  occurrence := 600
  context := context
  store := some StorageMediumBoundaryExamples.store
  filePaths := some [(1,[10])]
  allocations := some []
  registries := some []
  widgets := some []
  passwords := some [⟨44,.file [10],7⟩]
  commands := [] }

def passwordOnly : Request := {base with
  context := {context with
    sensitivity := none
    actors := none
    capabilities := none
    intendedRead := none
    intendedWrite := none
    mechanisms := none
    knownKeys := none}
  commands := [.check .password (.file [20])] }

def passwordUse : Request := {base with commands :=
  [.setPassword 44 (.file [20]) 8 .clear,.comparePassword 44 3 8] }

def historicalPassword : Request := {base with commands :=
  [.check .password (.file [10]),.setPassword 44 (.file [20]) 8 .clear,.check .password (.file [10])] }

def initialPasswordCompare : Request := {base with commands := [.comparePassword 44 3 7]}

def sealed : Request := {base with store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [900]⟩]}
def nativeCheck : Request := {sealed with commands := [.check .nativeACL (.file [10]),.check .access (.file [10])]}

def eraseAccess : Request := {sealed with
  context := {context with capabilities := some [((3,.file 1,.read),false),((3,.file 1,.write),false),((3,.file 1,.erase),true)]}
  commands := [.check .access (.file [20])] }

def unknownNative : Request := {sealed with context := {context with
  mechanisms := some [(.file 1,⟨50,.filesystem,none⟩)]}, commands := [.check .nativeACL (.file [10])]}

def unknownSensitivity : Request := {base with
  context := {context with sensitivity := none}
  commands := [.write (.file [20]) [.idealSealed 50 7],.check .file (.file [10]),.remove (.file [10])]}

def rawSealed : Request := {sealed with
  context := {context with capabilities := some [((3,.file 1,.read),true)]}
  commands := [.read 3 (.file [20]),.recover 0,.remove (.file [10])]}

def registryUse : Request := {base with
  registries := some [⟨4,[],[[10]]⟩]
  commands := [.check .registry (.file [10]),.registryRemove 4 [20],.registryGet 4 [20]] }

def registrySetRead : Request := {base with commands :=
  [.bindRegistry 4 [],.registrySet 4 [20] [.idealSealed 50 7],.registryGet 4 [20]] }

def bareRegistryLabel : Request := {base with commands := [.bindRegistry 4 [],.check .registry (.file [10])]}

def registryEscape : Request := {base with
  context := {context with routes := context.routes ++ [([40],.direct),([40,41],.direct),([40,42],.alias [10])]}
  store := some (StorageMediumBoundaryExamples.store ++ [⟨2,some 0,40,.directory⟩,⟨3,some 2,41,.data [0]⟩])
  filePaths := some [(1,[10]),(3,[40,41])]
  commands := [.bindRegistry 4 [40],.registrySet 4 [42] [.clear 8]] }

def heapBase : Request := {base with
  store := some [⟨0,none,0,.directory⟩]
  filePaths := some []
  allocations := some [⟨0,.structure 1,1,[700]⟩]
  passwords := some [] }
def pointer : Pointer := StorageMediumBoundaryExamples.pointer

def widgetUse : Request := {heapBase with
  widgets := some [⟨5,pointer,true⟩]
  commands := [.widgetGet 5,.widgetRender 5] }

def widgetChecks : Request := {heapBase with commands :=
  [.bindWidget 5 pointer true,.check .gui (.memory pointer),.check .memory (.memory pointer)] }

def widgetRewrite : Request := {heapBase with
  widgets := some [⟨5,pointer,true⟩]
  commands := [.widgetSet 5 [.idealSealed 50 7],.widgetGet 5] }

def widgetRemove : Request := {heapBase with
  widgets := some [⟨5,pointer,true⟩]
  commands := [.check .gui (.memory pointer),.widgetRemove 5,.widgetGet 5] }

def executable : Request := {base with
  store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.source [.binding 700,.emit 0]⟩]
  commands := [.executeImage [20] 3,.check .executable (.file [10]),.check .file (.file [20])] }

def dataImage : Request := {base with commands := [.check .executable (.file [10])]}
def zeroBudgetImage : Request := {executable with
  context := {context with imageBudget := some 0}
  commands := [.check .executable (.file [10])] }

def allocationFailure : Request := {heapBase with
  allocations := some [⟨0,.structure 1,1,[700]⟩,⟨0,.structure 1,1,[900]⟩,⟨1,.structure 1,1,[701]⟩]
  commands := [.bindWidget 5 pointer false] }

/-- Reusing a deleted node id creates a fresh version. Old checks continue to
refer to their complete original snapshot; no current-read claim is inherited. -/
def recreatedFile : Request := {base with commands :=
  [.check .file (.file [10]),.remove (.file [20]),
    .create [] 10 1 (.data [900]),.check .file (.file [10])] }

/-- Both requests permit reading bytes, but only the cleartext carrier is recoverable
without keys. All intended decisions are explicit, including write and erase. -/
def unauthorizedRead : Request := {base with
  context := {context with capabilities := some [((3,.file 1,.read),true),((3,.file 1,.write),false),((3,.file 1,.erase),false)]}
  commands := [.read 3 (.file [20]),.recover 0,.check .access (.file [10])] }
def sealedReadable : Request := {unauthorizedRead with
  store := sealed.store
  context := {unauthorizedRead.context with knownKeys := some []} }
def sealedPasswordCompare : Request := {sealed with
  context := {context with knownKeys := some [(3,50)]}
  commands := [.comparePassword 44 3 7,.check .password (.file [10])] }

end CWE.StorageMediumRuntimeExamples

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev reference := StorageMediumRuntimeExamples.base
abbrev context := StorageMediumRuntimeExamples.context
abbrev sealedReference := StorageMediumRuntimeExamples.sealed
abbrev heapReference := StorageMediumRuntimeExamples.heapBase
abbrev pointer := StorageMediumRuntimeExamples.pointer

def rawPassword : Request := StorageMediumRuntimeExamples.passwordOnly
def encodedPassword : Request := {reference with
  store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [800]⟩]
  commands := [.check .password (.file [10])] }
def sealedPassword : Request := {sealedReference with commands := [.check .password (.file [10])]}
def nonPassword : Request := {reference with
  context := {context with sensitivity := some [(7,true),(8,true)]}
  store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [700]⟩,⟨2,some 0,30,.data [701]⟩]
  filePaths := some [(1,[10]),(2,[30])]
  commands := [.check .password (.file [30])] }
def rawFile : Request := {reference with commands := [.check .file (.file [20])]}
def sealedFile : Request := {sealedReference with commands := [.check .file (.file [20])]}
def rawRegistry : Request := {reference with commands :=
  [.bindRegistry 4 [],.registrySet 4 [20] [.clear 7],.check .registry (.file [10])]}
def sealedRegistry : Request := {reference with commands :=
  [.bindRegistry 4 [],.registrySet 4 [20] [.idealSealed 50 7],.check .registry (.file [10])]}
def rawMemory : Request := {heapReference with commands := [.check .memory (.memory pointer)]}
def sealedMemory : Request := {heapReference with
  allocations := some [⟨0,.structure 1,1,[900]⟩]
  commands := [.check .memory (.memory pointer)] }
def rawGUI : Request := {heapReference with commands := [.bindWidget 5 pointer true,.check .gui (.memory pointer)]}
def sealedGUI : Request := {heapReference with
  allocations := some [⟨0,.structure 1,1,[900]⟩]
  commands := [.bindWidget 5 pointer true,.check .gui (.memory pointer)] }
def rawImage : Request := {StorageMediumRuntimeExamples.executable with commands := [.check .executable (.file [20])]}
def sealedImage : Request := {rawImage with
  store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.source [.binding 900,.emit 0]⟩] }
def nativeAbsent : Request := StorageMediumRuntimeExamples.nativeCheck
def nativePresent : Request := {sealedReference with
  context := {context with mechanisms := some [(.file 1,⟨50,.filesystem,some true⟩)]}
  commands := [.check .nativeACL (.file [10])] }
def unauthorizedErase : Request := StorageMediumRuntimeExamples.eraseAccess

abbrev externalDenial := nativeAbsent


end CWE.StorageMediumExamples
