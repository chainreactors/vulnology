namespace CWE.DirectInheritance

structure Hierarchy (Class : Type) where
  /-- Parent-before-child order, as evidence that inheritance is acyclic. -/
  classes : List Class
  /-- Ordered pairs of (derived class, immediate base class). -/
  inheritance : List (Class × Class)

variable {Class : Type} [DecidableEq Class]

def Hierarchy.orderedEdge (hierarchy : Hierarchy Class) (edge : Class × Class) : Bool :=
  match hierarchy.classes.idxOf? edge.1, hierarchy.classes.idxOf? edge.2 with
  | some child, some base => base < child
  | _, _ => false

def Hierarchy.Complete (hierarchy : Hierarchy Class) (base : Class) : Prop :=
  hierarchy.classes.Nodup ∧ base ∈ hierarchy.classes ∧ hierarchy.inheritance.all hierarchy.orderedEdge = true

instance (hierarchy : Hierarchy Class) (base : Class) : Decidable (hierarchy.Complete base) := by
  unfold Hierarchy.Complete
  infer_instance

/-- A child count requires a resolved, complete inheritance inventory. -/
def Hierarchy.directChildren (hierarchy : Hierarchy Class) (base : Class) : Option (List Class) :=
  if hierarchy.Complete base then
    some ((hierarchy.inheritance.filterMap fun (child, parent) => if parent == base then some child else none).eraseDups)
  else none

def Hierarchy.parentIds (hierarchy : Hierarchy Class) (child : Class) : List Class :=
  (hierarchy.inheritance.filterMap fun (derived, base) => if derived == child then some base else none).eraseDups

/-- Immediate parents use the same complete order as the child count. -/
def Hierarchy.directParents (hierarchy : Hierarchy Class) (child : Class) : Option (List Class) :=
  if hierarchy.Complete child then some (hierarchy.parentIds child) else none

/-- All ancestors are computed from earlier classes in the validated order. -/
def Hierarchy.ancestors (hierarchy : Hierarchy Class) (child : Class) : Option (List Class) := do
  if !(decide (hierarchy.Complete child)) then none else
    let prior ← hierarchy.classes.foldlM (fun prior current => do
      let direct := hierarchy.parentIds current
      let inherited ← direct.mapM fun parent => (prior.find? fun row => row.1 == parent).map Prod.snd
      return (current, (direct ++ inherited.flatten).eraseDups) :: prior) ([] : List (Class × List Class))
    (prior.find? fun row => row.1 == child).map Prod.snd

end CWE.DirectInheritance
