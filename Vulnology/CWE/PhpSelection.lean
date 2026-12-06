import Vulnology.Mod.ResourceNames
import Vulnology.CWE.FunctionalitySourceSphere
import Vulnology.CWE.DynamicallyIdentifiedVariable
import Vulnology.CWE.NeutralizationModel
import Vulnology.Mod.InputListProtection
import Vulnology.CWE.SearchOrder

namespace CWE.PHP

inductive IncludeForm where | includeFile | requireFile | includeOnce | requireOnce deriving DecidableEq, Repr

/-- One occurrence of a PHP inclusion operation. Name construction, upstream
selection, passage to the language construct, resolution and use are distinct. -/
structure Inclusion (R I N T : Type) where
  names : ResourceNaming R I N T
  operation : R → Option IncludeForm

variable {R I N T S : Type}

def _root_.CWE.ImproperControlOfPHPIncludeFilename (m : Inclusion R I N T) (r : R) (i : I) (n : N) : Prop :=
  m.operation r ≠ none ∧ m.names.reference.inScope r ∧ m.names.received r i ∧ m.names.identifier r i n ∧
    m.names.reference.supplied r n ∧ m.names.inputRestriction.Applies (r,i) ∧ ¬ m.names.inputRestriction.property (r,i)

theorem excluded_operand {m : Inclusion R I N T} {r i n} (notSubmitted : ¬ m.names.reference.supplied r n) :
    ¬ ImproperControlOfPHPIncludeFilename m r i n := fun h => notSubmitted h.2.2.2.2.1

theorem permitted_operand {m : Inclusion R I N T} {r i n} (allowed : m.names.inputRestriction.property (r,i)) :
    ¬ ImproperControlOfPHPIncludeFilename m r i n := fun h => h.2.2.2.2.2.2 allowed

theorem include_to_706 {m : Inclusion R I N T} {r i n t} (bad : ImproperControlOfPHPIncludeFilename m r i n)
    (resolved : m.names.reference.resolves r n t) (used : m.names.reference.uses r n t)
    (outside : ¬ m.names.reference.intended r t) : IncorrectlyResolvedReference m.names.reference r :=
  ⟨bad.2.1,n,t,bad.2.2.2.2.1,resolved,used,outside⟩

theorem include_without_706 {m : Inclusion R I N T} {r i n} (bad : ImproperControlOfPHPIncludeFilename m r i n)
    (contained : ∀ name t, m.names.reference.uses r name t → m.names.reference.intended r t) :
    ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ IncorrectlyResolvedReference m.names.reference r := by
  refine ⟨bad,?_⟩
  rintro ⟨_,name,t,_,_,used,outside⟩
  exact outside (contained _ _ used)

theorem include_to_829 {m : Inclusion R I N T} {r i n} (bad : ImproperControlOfPHPIncludeFilename m r i n)
    (artifact : ComponentInclusion S T) (policy : FunctionalityPolicy S T)
    (resolve : m.names.reference.resolves r n artifact.component)
    (incorporated : m.names.reference.supplied r n → m.names.reference.resolves r n artifact.component → artifact.included)
    (executable : policy.executable artifact.component) (outside : policy.intendedSource artifact.supplier artifact.component = some false) :
    InclusionOfFunctionalityFromUntrustedControlSphere artifact policy :=
  ⟨incorporated bad.2.2.2.2.1 resolve,executable,outside⟩

theorem include_without_829 {m : Inclusion R I N T} {r i n} (bad : ImproperControlOfPHPIncludeFilename m r i n)
    (artifact : ComponentInclusion S T) (policy : FunctionalityPolicy S T)
    (approved : policy.intendedSource artifact.supplier artifact.component = some true) :
    ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ InclusionOfFunctionalityFromUntrustedControlSphere artifact policy :=
  ⟨bad,FunctionalityPolicy.approved approved⟩

theorem include_without_generated_segment {m : Inclusion R I N T} {r i n} {Wire Meaning : Type}
    (bad : ImproperControlOfPHPIncludeFilename m r i n)
    (c : CodeFlow I Wire Meaning) (absent : ∀ w, ¬ c.reaches i w (c.use i)) :
    ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ CodeInjection c i := by
  refine ⟨bad,?_⟩
  rintro ⟨_,_,_,_,wire,_,_,reached⟩
  exact absent wire reached

theorem include_with_fixed_search {m : Inclusion R I N T} {r i n} (bad : ImproperControlOfPHPIncludeFilename m r i n)
    (order : SearchOrder R C L) (authority : SearchPathAuthority R A C) (target : SearchTarget R C L T)
    (path : List L) (fixed : ∀ c p, order.path r c = some p → p = path) :
    ImproperControlOfPHPIncludeFilename m r i n ∧ ¬ UntrustedSearchPath order authority target r :=
  ⟨bad,SearchOrder.fixed_excludes_external path fixed authority target⟩

end CWE.PHP

namespace CWE.RuntimeName
variable {R N T : Type}

/-- Includes symbols in first-class function cells, named functions and ordinary
dictionary entries. Only a symbol-level lookup can exhibit dynamic evaluation. -/
inductive NameSpace where | variable | functionName | dictionary deriving DecidableEq, Repr
inductive Action where | read | write | call deriving DecidableEq, Repr

def NameSpace.evaluates : NameSpace → Action → Bool
  | .variable,_ | .functionName,.call => true
  | _,_ => false

structure DynamicNames (O N T : Type) where
  influenced : O → N → Prop
  binds : O → N → T → NameSpace → Prop
  access : O → Action → AccessControl T

def _root_.CWE.DynamicVariableEvaluation (m : DynamicNames R N T) (o : R) (n : N) (t : T)
    (space : NameSpace) (action : Action) : Prop :=
  m.influenced o n ∧ m.binds o n t space ∧ space.evaluates action = true ∧ UnauthorizedAccess (m.access o action) t

theorem dictionary_only {m : DynamicNames R N T} {o n t action} :
    ¬ DynamicVariableEvaluation m o n t .dictionary action := by
  rintro ⟨_,_,isSymbol,_⟩
  cases action <;> cases isSymbol

theorem internal_name {m : DynamicNames R N T} {o n t space action} (internal : ¬ m.influenced o n) :
    ¬ DynamicVariableEvaluation m o n t space action := fun h => internal h.1

theorem authorized_name {m : DynamicNames R N T} {o n t space action} (allowed : (m.access o action).intended t) :
    ¬ DynamicVariableEvaluation m o n t space action := fun h => h.2.2.2.2.1 allowed

def DynamicNames.variableAccess (m : DynamicNames R N T) (o : R) : CodeResourceAccess T :=
  ⟨m.access o .read,m.access o .write⟩

theorem dynamic_to_914 {m : DynamicNames R N T} {o n t action} (bad : DynamicVariableEvaluation m o n t .variable action)
    (variableAction : action = .read ∨ action = .write) :
    ImproperControlOfDynamicallyIdentifiedVariables (m.variableAccess o) (fun key cell => m.binds o key cell .variable) t := by
  refine ⟨⟨n,bad.2.1⟩,?_⟩
  rcases variableAction with rfl | rfl
  · exact Or.inl bad.2.2.2
  · exact Or.inr bad.2.2.2

theorem dynamic_without_914 {m : DynamicNames R N T} {o n t space action}
    (bad : DynamicVariableEvaluation m o n t space action) (noCell : ∀ key, ¬ m.binds o key t .variable) :
    DynamicVariableEvaluation m o n t space action ∧
      ¬ ImproperControlOfDynamicallyIdentifiedVariables (m.variableAccess o) (fun key cell => m.binds o key cell .variable) t :=
  ⟨bad,CodeResourceAccess.static_binding noCell⟩

theorem safe_list_independent {m : DynamicNames R N T} {o n t space action} (bad : DynamicVariableEvaluation m o n t space action)
    (p : InputListProtection N K) (safe : ∀ key, p.Applies key → p.Listed key → p.validation.property key) :
    DynamicVariableEvaluation m o n t space action ∧ ¬ PermissiveAllowlist p n :=
  ⟨bad,safeAllowlistedInputs_exclude_permissiveAllowlist safe n⟩

end CWE.RuntimeName

namespace CWE.PHP.ObservedSelection
open CWE.RuntimeName

def includeSite (form : Option IncludeForm) (sent allowed : Bool) : Inclusion Unit Unit Unit Unit :=
  let v : InputValidation (Unit × Unit) :=
    ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => if sent then some true else none⟩,fun _ => allowed = true⟩
  ⟨⟨⟨fun _ => True,fun _ _ => sent = true,fun _ _ _ => sent = true,fun _ _ => True,fun _ _ _ => sent = true⟩,
     fun _ _ => True,fun _ _ _ => True,fun _ _ => True,fun _ _ _ => True,v,v⟩,fun _ => form⟩

theorem include_decision (form : Option IncludeForm) (sent allowed : Bool) :
    ImproperControlOfPHPIncludeFilename (includeSite form sent allowed) () () () ↔ form ≠ none ∧ sent = true ∧ allowed = false := by
  simp [ImproperControlOfPHPIncludeFilename,includeSite,InputValidation.Applies]

def nameSite (s : NameSpace) (bound authorized : Bool) : DynamicNames Unit Unit Unit :=
  ⟨fun _ _ => True,fun _ _ _ actual => actual = s ∧ bound = true,fun _ _ =>
    ⟨fun _ => True,fun _ => authorized = true,fun _ => True,fun _ => True⟩⟩

theorem name_decision (s : NameSpace) (a : Action) (bound permitted : Bool) :
    DynamicVariableEvaluation (nameSite s bound permitted) () () () s a ↔ bound = true ∧ s.evaluates a = true ∧ permitted = false := by
  simp [DynamicVariableEvaluation,nameSite,UnauthorizedAccess]

end CWE.PHP.ObservedSelection
