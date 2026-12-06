import Vulnology.CWE.CallableDataAccess
import Vulnology.CWE.ResourceAmplification

namespace VulnologyTests.Proofs.CallableDataAccess__ResourceAmplification

theorem case_1073_to_405_metered_work : (
open CWE in ∀ {S K O R : Type} [DecidableEq S] (role : Option CallableDataAccess.ClientRole) (sites : Option (CallableDataAccess.Sites S K))
    (charge : Option (CallableDataAccess.Sites S K) → O → Option (ResourceImpact R)) (o : O) (r : R)
    (limit count work spent : Nat) (reachable gated : Prop),
  CallableDataAccess.clientMeasure role sites = .ok count → ExcessiveNonSqlClientDataAccesses role sites limit →
  charge sites o = some ⟨r, .consumed, work⟩ → count ≤ work → reachable → spent ≤ limit → ¬ gated →
  AsymmetricResourceConsumption (ResourceExchange.observed charge sites o ⟨r, .consumed, work⟩ limit spent reachable gated)
) :=
open CWE in fun role sites charge o r limit count work spent reachable gated counted ⟨n,seen,over⟩ recorded cost induced cheap ungated => by
  have eq : count = n := by simpa [counted, Except.toOption] using seen
  exact ResourceExchange.observed_amplifies recorded induced cost (eq ▸ over) cheap ungated

theorem case_1073_inducement_boundary : (
open CWE in ∀ {S K O R : Type} [DecidableEq S] (role : Option CallableDataAccess.ClientRole) (sites : Option (CallableDataAccess.Sites S K))
    (charge : Option (CallableDataAccess.Sites S K) → O → Option (ResourceImpact R)) (o : O) (r : R)
    (limit count work spent : Nat) (reachable gated : Prop),
  CallableDataAccess.clientMeasure role sites = .ok count → ExcessiveNonSqlClientDataAccesses role sites limit → charge sites o = none → ¬ AsymmetricResourceConsumption (ResourceExchange.observed charge sites o ⟨r, .consumed, work⟩ limit spent reachable gated)
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ _ _ _ missing => ResourceExchange.unobserved_excludes missing

theorem case_1084_to_405_metered_work : (
open CWE in ∀ {S K O R : Type} [DecidableEq S] [DecidableEq K] (role : CallableDataAccess.Grouping) (sites : Option (CallableDataAccess.Sites S K))
    (charge : Option (CallableDataAccess.Sites S K) → O → Option (ResourceImpact R)) (o : O) (r : R)
    (limit count work spent : Nat) (reachable gated : Prop),
  CallableDataAccess.resourceMeasure role sites = .ok count → ExcessiveFileOrDataAccessOperations role sites limit →
  charge sites o = some ⟨r, .consumed, work⟩ → count ≤ work → reachable → spent ≤ limit → ¬ gated →
  AsymmetricResourceConsumption (ResourceExchange.observed charge sites o ⟨r, .consumed, work⟩ limit spent reachable gated)
) :=
open CWE in fun role sites charge o r limit count work spent reachable gated counted ⟨n,seen,over⟩ recorded cost induced cheap ungated => by
  have eq : count = n := by simpa [counted, Except.toOption] using seen
  exact ResourceExchange.observed_amplifies recorded induced cost (eq ▸ over) cheap ungated

theorem case_1084_inducement_boundary : (
open CWE in ∀ {S K O R : Type} [DecidableEq S] [DecidableEq K] (role : CallableDataAccess.Grouping) (sites : Option (CallableDataAccess.Sites S K))
    (charge : Option (CallableDataAccess.Sites S K) → O → Option (ResourceImpact R)) (o : O) (r : R)
    (limit count work spent : Nat) (reachable gated : Prop),
  CallableDataAccess.resourceMeasure role sites = .ok count → ExcessiveFileOrDataAccessOperations role sites limit → charge sites o = none → ¬ AsymmetricResourceConsumption (ResourceExchange.observed charge sites o ⟨r, .consumed, work⟩ limit spent reachable gated)
) :=
open CWE in fun _ _ _ _ _ _ _ _ _ _ _ _ _ missing => ResourceExchange.unobserved_excludes missing

end VulnologyTests.Proofs.CallableDataAccess__ResourceAmplification
