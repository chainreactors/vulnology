/-! An architecture records layer order, control identity and actual directed
calls. The approved layer-count policy is supplied separately. -/
namespace CWE.ArchitectureLayers

inductive LayerRef (Layer : Type) where
  | horizontal (id : Layer)
  | verticalUtility (id : Layer)
  deriving DecidableEq

structure Manifest (Layer Control : Type) where
  horizontal : List Layer
  verticalUtilities : List Layer
  placements : List (Control × LayerRef Layer)
  calls : List (Control × Control)

structure ApprovedRange where
  minimum : Nat
  maximum : Nat
  ordered : minimum ≤ maximum

variable {Layer Control : Type} [DecidableEq Layer] [DecidableEq Control]

def Manifest.layerDeclared (architecture : Manifest Layer Control) : LayerRef Layer → Bool
  | .horizontal id => (architecture.horizontal.filter (· == id)).length == 1
  | .verticalUtility id => (architecture.verticalUtilities.filter (· == id)).length == 1

def Manifest.layerOf (architecture : Manifest Layer Control) (control : Control) : Option (LayerRef Layer) :=
  match architecture.placements.filter (fun placement => placement.1 == control) with
  | [(_, layer)] => if architecture.layerDeclared layer then some layer else none
  | [] | _ :: _ :: _ => none

/-- Unbound call endpoints and ambiguous inventories cannot serve as evidence
for either a finding or its absence. -/
def Manifest.Complete (architecture : Manifest Layer Control) : Prop :=
  architecture.horizontal.Nodup ∧ architecture.verticalUtilities.Nodup ∧
  (architecture.placements.map Prod.fst).Nodup ∧
  architecture.placements.all (fun placement => architecture.layerDeclared placement.2) = true ∧
  architecture.calls.all (fun (caller, callee) =>
    (architecture.layerOf caller).isSome && (architecture.layerOf callee).isSome) = true

instance (architecture : Manifest Layer Control) : Decidable architecture.Complete := by
  unfold Manifest.Complete
  infer_instance

/-- A resolved vertical utility has no horizontal depth. An unresolved
endpoint stays unknown instead of being reported as an ordinary non-skip. -/
def Manifest.skipsLayer (architecture : Manifest Layer Control) (caller callee : Control) : Option Bool := do
  let first ← architecture.layerOf caller
  let second ← architecture.layerOf callee
  match first, second with
  | .horizontal origin, .horizontal target =>
      let originDepth ← architecture.horizontal.idxOf? origin
      let targetDepth ← architecture.horizontal.idxOf? target
      return decide (originDepth + 1 < targetDepth)
  | .verticalUtility _, _ | _, .verticalUtility _ => return false

def Manifest.reusedControl (architecture : Manifest Layer Control)
    (first second : Control × Control) : Option Bool := do
  let origin ← architecture.layerOf first.1
  let otherOrigin ← architecture.layerOf second.1
  let _ ← architecture.layerOf first.2
  let _ ← architecture.layerOf second.2
  return first.2 == second.2 && decide (origin ≠ otherOrigin)

end CWE.ArchitectureLayers
