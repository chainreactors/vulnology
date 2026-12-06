import Vulnology.CWE.OpensslContext

namespace VulnologyTests.Proofs.OpensslContext

theorem case_593_context_write : (
open CWE CWE.OpenSSL in OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeContext 4] 4 1
) :=
CWE.OpenSSL.context_order

theorem case_593_different_context : (
open CWE CWE.OpenSSL in ¬ OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeContext 5] 5 1
) :=
CWE.OpenSSL.unrelated_context

theorem case_593_session_option : (
open CWE CWE.OpenSSL in ¬ OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9, .writeSSL 9] 4 1
) :=
CWE.OpenSSL.session_option

theorem case_593_configured_first : (
open CWE CWE.OpenSSL in ¬ OpenSSLContextModifiedAfterSSLCreation [.writeContext 4, .beginSSL 4 9] 4 0
) :=
CWE.OpenSSL.configured_first

theorem case_593_phase_iff : (
open CWE CWE.OpenSSL in ∀ t c i, OpenSSLContextModifiedAfterSSLCreation t c i ↔ OperationInWrongPhase (phases t) c i
) :=
CWE.OpenSSL.phase_iff

theorem case_593_other_phase : (
open CWE CWE.OpenSSL in ∀ (isFrozen : Nat → Nat → Prop), isFrozen 9 1 → OperationInWrongPhase (frozenSession [.beginSSL 4 9,.writeSSL 9] isFrozen) 9 1 ∧ ¬ OpenSSLContextModifiedAfterSSLCreation [.beginSSL 4 9,.writeSSL 9] 4 1
) :=
CWE.OpenSSL.other_phase

theorem case_593_to_1390 : (
open CWE CWE.OpenSSL in ∀ {S I E : Type} {t ctx index} {child : S → Nat} {m : Authentication S I E} {s}, OpenSSLContextModifiedAfterSSLCreation t ctx index → (t.take index).contains (.beginSSL ctx (child s)) = true → m.Applies s → m.check s = some true → ¬ m.Proven s → WeakAuthentication (affectedAuthentication t ctx index child m) s
) :=
CWE.OpenSSL.to_1390

theorem case_593_sufficient_child : (
open CWE CWE.OpenSSL in ∀ {S I E : Type} {t ctx index} {child : S → Nat} {m : Authentication S I E} {s}, OpenSSLContextModifiedAfterSSLCreation t ctx index → m.CheckSufficient s → OpenSSLContextModifiedAfterSSLCreation t ctx index ∧ ¬ WeakAuthentication (affectedAuthentication t ctx index child m) s
) :=
CWE.OpenSSL.sufficient_child

end VulnologyTests.Proofs.OpensslContext
