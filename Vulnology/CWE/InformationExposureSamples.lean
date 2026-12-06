import Vulnology.Mod.InformationExposureRuntime

namespace CWE.InformationExposureExamples
open InformationExposureRuntime

def raw : Program := ⟨.append (.literal 0) (.field 1), false⟩
def safe : Program := { raw with scrub := true }
def sample (sink : Sink := .error .product) : Request where
  occurrence := 4
  values := some [(1, 8421)]
  sensitivity := some [(0, false), (8421, true), (84, false)]
  authorization := some [((7, 0), true), ((7, 8421), false), ((7, 84), true)]
  access := some [((7, 9), true)]
  observer := some (some 7)
  sink := some sink
  publication := some 9
  writerAvailable := some true
  logHistory := [(2, [0])]

def prepared (sink : Sink) : Prepared :=
  ⟨[(0, false), (8421, true)], some 7, [((7, 0), true), ((7, 8421), false)], some true, sink⟩

def effects (sink : Sink) : Effects :=
  let emitted := build false (prepared sink) (sample sink)
  let published := publish (some 9) emitted.deliverable
  let reading := match published with
    | none => Reading.notPublished
    | some resource => Reading.obtained resource.id 7 resource.content
  ⟨emitted.artifact, emitted.logs, emitted.debugCode, published, reading⟩

end CWE.InformationExposureExamples
