import Vulnology.CWE.MemberVisibility

namespace CWE.Encapsulation

/-- One source-level operation of a declared method on a resolved variable.
A host can supply a different interpretation of variable and operation sites. -/
structure MethodAccess (Method Variable Site : Type) where
  publicMethod : Method → Prop
  privateVariable : Variable → Prop
  readsOrModifies : Method → Variable → Site → Prop

end CWE.Encapsulation

namespace CWE

/-- The structural condition in the CWE-767 description. -/
def PublicMethodAccessesPrivateVariable (m : Encapsulation.MethodAccess Method Variable Site)
    (method : Method) (variableId : Variable) : Prop :=
  m.publicMethod method ∧ m.privateVariable variableId ∧ ∃ site, m.readsOrModifies method variableId site

/-- The title further qualifies the accessed variable as critical. -/
def AccessToCriticalPrivateVariableViaPublicMethod (m : Encapsulation.MethodAccess Method Variable Site)
    (critical : Variable → Prop) (method : Method) (variableId : Variable) : Prop :=
  critical variableId ∧ PublicMethodAccessesPrivateVariable m method variableId

end CWE

namespace CWE.Encapsulation

structure SelectedAccess where
  methodSite : Nat
  variableSite : Nat
  methodVisibility : Visibility
  variableVisibility : Visibility
  accessSites : List Nat
  critical : Bool

def SelectedAccess.model (a : SelectedAccess) : MethodAccess Nat Nat Nat where
  publicMethod := fun m => m = a.methodSite ∧ a.methodVisibility = .publicAccess
  privateVariable := fun v => v = a.variableSite ∧ a.variableVisibility = .privateAccess
  readsOrModifies := fun m v s => m = a.methodSite ∧ v = a.variableSite ∧ s ∈ a.accessSites

def SelectedAccess.Critical (a : SelectedAccess) (v : Nat) : Prop := v = a.variableSite ∧ a.critical = true

def SelectedAccess.structural (a : SelectedAccess) : Bool :=
  a.methodVisibility == .publicAccess && a.variableVisibility == .privateAccess && !a.accessSites.isEmpty

def SelectedAccess.violated (a : SelectedAccess) : Bool := a.critical && a.structural

theorem SelectedAccess.structural_iff (a : SelectedAccess) :
    a.structural = true ↔ PublicMethodAccessesPrivateVariable a.model a.methodSite a.variableSite := by
  simp [structural, PublicMethodAccessesPrivateVariable, model, ← List.length_pos_iff_exists_mem, List.length_pos_iff, List.isEmpty_iff, and_assoc]

theorem SelectedAccess.violated_iff (a : SelectedAccess) :
    a.violated = true ↔ AccessToCriticalPrivateVariableViaPublicMethod a.model a.Critical a.methodSite a.variableSite := by
  simp [violated, structural_iff, AccessToCriticalPrivateVariableViaPublicMethod, Critical]

end CWE.Encapsulation
