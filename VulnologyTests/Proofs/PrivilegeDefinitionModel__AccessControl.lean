import Vulnology.CWE.PrivilegeDefinitionModel
import Vulnology.CWE.AccessControl

namespace VulnologyTests.Proofs.PrivilegeDefinitionModel__AccessControl

theorem case_267_to_269_same_event : (
open CWE in ∀ {A P C : Type} (d : PrivilegeDefinition A P C) (m : PrivilegeManagement A P C) (a : A), (d.inScope a → m.inScope a) →
 (∀ p c, d.allows a (d.With a p) c → m.sphere m.actual a c) →
 (∀ p c, m.sphere m.expected a c → d.intended a (d.With a p) c) →
 UnsafePrivilegeDefinition d a → ImproperPrivilegeManagement m a
) :=
open CWE in fun d m a scope effective intended bad => by
  obtain ⟨inScope, p, c, _, allowed, _, denied, _⟩ := bad
  exact excessPrivilege_implies_improperPrivilegeManagement (scope inScope) (effective p c allowed) (fun permitted => denied (intended p c permitted))

theorem case_268_to_269_same_event : (
open CWE in ∀ {A P C : Type} (d : PrivilegeDefinition A P C) (m : PrivilegeManagement A P C) (a : A), (d.inScope a → m.inScope a) →
 (∀ p q c, d.allows a (d.WithPair a p q) c → m.sphere m.actual a c) →
 (∀ p q c, m.sphere m.expected a c → d.intended a (d.WithPair a p q) c) →
 PrivilegeChaining d a → ImproperPrivilegeManagement m a
) :=
open CWE in fun d m a scope effective intended bad => by
  obtain ⟨inScope, p, q, c, _, _, allowed, _, _, _, denied, _⟩ := bad
  exact excessPrivilege_implies_improperPrivilegeManagement (scope inScope) (effective p q c allowed) (fun permitted => denied (intended p q c permitted))

end VulnologyTests.Proofs.PrivilegeDefinitionModel__AccessControl
