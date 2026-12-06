import Vulnology.Theories.Material

namespace CWE.EJBDeployment

inductive View where | Remote | Local
  deriving DecidableEq, Lean.FromJson

structure Method where
  bean : String
  view : View
  name : String
  params : List String
  deriving DecidableEq, Lean.FromJson

inductive Effect where | readsData | writesData | business
  deriving DecidableEq, Lean.FromJson

structure PublishedMethod where
  method : Method
  entityBean : Bool
  interfaceDeclared : Bool
  effect : Effect

inductive Audience where | everyone | role (name : String)
  deriving DecidableEq, Lean.FromJson

structure Pattern where
  bean : String
  view : Option View
  name : String
  params : Option (List String)
  deriving DecidableEq, Lean.FromJson

def Pattern.matches (p : Pattern) (m : Method) : Bool :=
  p.bean == m.bean && p.view.all (· == m.view) && (p.name == "*" || p.name == m.name) &&
    p.params.all (· == m.params)

structure Grant where
  method : Pattern
  audience : Audience
  deriving Lean.FromJson

structure Permissions where
  grants : List Grant
  exclusions : List Pattern
  deriving Lean.FromJson

def Permissions.grantsTo (p : Permissions) (m : Method) (belongs : String → Bool) : Bool :=
  !p.exclusions.any (·.matches m) && p.grants.any fun g =>
    g.method.matches m && match g.audience with | .everyone => true | .role name => belongs name

structure Rights where
  method : Method
  declared : Bool
  granted : Bool
  intended : Bool

end CWE.EJBDeployment

namespace CWE

def EntityBeanDeclaredRemote (e : EJBDeployment.PublishedMethod) : Prop :=
  e.entityBean = true ∧ e.method.view = .Remote ∧ e.interfaceDeclared = true ∧ e.effect ≠ .business

instance (e : EJBDeployment.PublishedMethod) : Decidable (EntityBeanDeclaredRemote e) := by
  unfold EntityBeanDeclaredRemote
  infer_instance

def WeakEJBMethodPermissions (e : EJBDeployment.Rights) : Prop :=
  e.declared = true ∧ e.granted = true ∧ e.intended = false

instance (e : EJBDeployment.Rights) : Decidable (WeakEJBMethodPermissions e) := by
  unfold WeakEJBMethodPermissions
  infer_instance

end CWE
