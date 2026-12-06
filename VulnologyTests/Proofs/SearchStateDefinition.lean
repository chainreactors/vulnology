import Vulnology.CWE.SearchStateDefinition

namespace VulnologyTests.Proofs.SearchStateDefinition

theorem case_426_to_642 : (
open CWE SearchOrder in ∀ {O C L A R Slot Op : Type} {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R} {state : StoredState O (List L) Slot A Op} {o : O} (_ : UntrustedSearchPath m a t o) (slot : C → Slot) (op : Op) (_ : ∀ c path, m.path o c = some path → state.stored o path (slot c)) (_ : ∀ c path, t.critical o → m.path o c = some path → state.critical o path) (_ : ∀ actor x y l r, a.external o actor → m.changed a o actor x y → t.canSelect o y l r → t.outsideProduct o l r → state.accessible o (slot y) actor op ∧ state.permitted o (slot y) actor op = some false), ExternalControlOfCriticalStateData state o
) :=
by intro O C L A R Slot Op m a t state o bad slot op record critical access; exact CWE.SearchOrder.path_to_state (m := m) (a := a) (t := t) (state := state) (o := o) (bad := bad) (slot := slot) (op := op) (record := record) (critical := critical) (access := access)

theorem case_426_to_673 : (
open CWE SearchOrder in ∀ {O C L A R Member B : Type} {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R} {sphere : SphereDefinition O A C Member R B} {o : O} (_ : UntrustedSearchPath m a t o) (_ : ∀ actor, a.external o actor → sphere.external o actor) (_ : ∀ actor c, a.external o actor → a.canSupply o actor c → sphere.canDefine o actor c) (_ : ∀ actor x y l r, a.external o actor → m.changed a o actor x y → t.canSelect o y l r → t.outsideProduct o l r → ∃ member b u v, sphere.grants o x member r b = some u ∧ sphere.grants o y member r b = some v ∧ u ≠ v), ExternalInfluenceOfSphereDefinition sphere o
) :=
by intro O C L A R Member B m a t sphere o bad external feasible decisions; exact CWE.SearchOrder.path_to_definition (m := m) (a := a) (t := t) (sphere := sphere) (o := o) (bad := bad) (external := external) (feasible := feasible) (decisions := decisions)

end VulnologyTests.Proofs.SearchStateDefinition
