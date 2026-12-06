import VulnologyExamples.CallableDataAccessExamples

namespace VulnologyTests.Proofs.CallableDataAccessExamples

theorem callable_access_client_total : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in ExcessiveNonSqlClientDataAccesses (some .nonSqlClient) mixed 2
) :=
by decide

theorem callable_access_combined : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in ExcessiveFileOrDataAccessOperations .combined mixed 4
) :=
by decide

theorem callable_access_per_resource_equality : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in CodeComplexityWithinLimit (resourceMeasure .perResource) (fun n limit => limit < n) mixed 2
) :=
by decide

theorem callable_access_separate_keys : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in ExcessiveFileOrDataAccessOperations .perResource mixed 1
) :=
by decide

theorem callable_access_client_at_limit : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in CodeComplexityWithinLimit (clientMeasure (some .nonSqlClient)) (fun n limit => limit < n) mixed 3
) :=
by decide

theorem callable_access_known_empty : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in resourceMeasure .combined empty = .ok 0 ∧ clientMeasure (some .nonSqlClient) empty = .ok 0
) :=
And.intro rfl rfl

theorem callable_access_missing_inventory : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in resourceMeasure .combined absent = .error .missingInventory ∧ clientMeasure (some .nonSqlClient) absent = .error .missingInventory
) :=
And.intro rfl rfl

theorem callable_access_duplicate_site : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in resourceMeasure .perResource duplicate = .error .duplicateSite ∧ clientMeasure (some .nonSqlClient) duplicate = .error .duplicateSite
) :=
And.intro rfl rfl

theorem callable_access_unknown_role : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in clientMeasure none mixed = .error .missingRole
) :=
rfl

theorem callable_access_other_role : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in clientMeasure (some .other) mixed = .error .outsideClientScope
) :=
rfl

theorem callable_access_same_inventory : (
open CWE CWE.CallableDataAccess CWE.CallableDataAccess.Examples in ∀ (s : Option (Sites Nat Nat)) (c r : Nat), r ≤ c → ExcessiveNonSqlClientDataAccesses (some .nonSqlClient) s c → ExcessiveFileOrDataAccessOperations .combined s r
) :=
by intro s c r limits h; exact CWE.client_excess_implies_combined_access_excess limits h

end VulnologyTests.Proofs.CallableDataAccessExamples
