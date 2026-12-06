import Vulnology.CWE.DatabaseConnectionPooling

namespace VulnologyTests.Proofs.DatabaseConnectionPooling

theorem case_1072_unpooled_reused : (
open CWE CWE.DatabaseConnection in DatabaseAccessWithoutConnectionPooling ([⟨1, .unpooled 7⟩, ⟨1, .unpooled 7⟩] : List (Access Nat Nat)) 1
) :=
by decide

theorem case_1072_pooled_distinct : (
open CWE CWE.DatabaseConnection in ¬ DatabaseAccessWithoutConnectionPooling ([⟨1, .pooled 7⟩, ⟨1, .pooled 8⟩] : List (Access Nat Nat)) 1
) :=
by decide

theorem case_1072_other_resource : (
open CWE CWE.DatabaseConnection in ¬ DatabaseAccessWithoutConnectionPooling ([⟨2, .unpooled 7⟩, ⟨1, .other⟩] : List (Access Nat Nat)) 1
) :=
by decide

theorem case_1072_empty : (
open CWE CWE.DatabaseConnection in ¬ DatabaseAccessWithoutConnectionPooling ([] : List (Access Nat Nat)) 1
) :=
by decide

theorem case_1072_mixed_route : (
open CWE CWE.DatabaseConnection in DatabaseAccessWithoutConnectionPooling ([⟨1, .pooled 4⟩, ⟨1, .unpooled 4⟩] : List (Access Nat Nat)) 1
) :=
by decide

theorem case_1072_append : (
open CWE CWE.DatabaseConnection in ∀ {R H : Type} (xs ys : List (Access R H)) r, DatabaseAccessWithoutConnectionPooling (xs ++ ys) r ↔ DatabaseAccessWithoutConnectionPooling xs r ∨ DatabaseAccessWithoutConnectionPooling ys r
) :=
@CWE.DatabaseConnection.append_iff

end VulnologyTests.Proofs.DatabaseConnectionPooling
