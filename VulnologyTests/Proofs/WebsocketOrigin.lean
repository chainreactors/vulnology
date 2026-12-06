import Vulnology.CWE.WebsocketOrigin

namespace VulnologyTests.Proofs.WebsocketOrigin

theorem case_1385_decision : (
open CWE CWE.WebSocketOrigin in ∀ (ws valid : Bool) (c : Option Bool), MissingOriginValidationInWebSockets (observation ws valid c) () ↔ ws ∧ c ≠ some valid
) :=
CWE.WebSocketOrigin.observation_iff

theorem case_1385_absent : (
open CWE CWE.WebSocketOrigin in MissingOriginValidationInWebSockets (observation true true none) ()
) :=
(CWE.WebSocketOrigin.observation_iff true true none).mpr (by decide)

theorem case_1385_false_accept : (
open CWE CWE.WebSocketOrigin in MissingOriginValidationInWebSockets (observation true false (some true)) ()
) :=
(CWE.WebSocketOrigin.observation_iff true false (some true)).mpr (by decide)

theorem case_1385_false_reject : (
open CWE CWE.WebSocketOrigin in MissingOriginValidationInWebSockets (observation true true (some false)) ()
) :=
(CWE.WebSocketOrigin.observation_iff true true (some false)).mpr (by decide)

theorem case_1385_approved : (
open CWE CWE.WebSocketOrigin in ¬ MissingOriginValidationInWebSockets (observation true true (some true)) ()
) :=
(not_congr (CWE.WebSocketOrigin.observation_iff true true (some true))).mpr (by decide)

theorem case_1385_denied : (
open CWE CWE.WebSocketOrigin in ¬ MissingOriginValidationInWebSockets (observation true false (some false)) ()
) :=
(not_congr (CWE.WebSocketOrigin.observation_iff true false (some false))).mpr (by decide)

theorem case_1385_other_protocol : (
open CWE CWE.WebSocketOrigin in ¬ MissingOriginValidationInWebSockets (observation false false none) ()
) :=
(not_congr (CWE.WebSocketOrigin.observation_iff false false none)).mpr (by decide)

theorem case_1385_to_346 : (
open CWE CWE.WebSocketOrigin in ∀ {R P : Type} {m : Model R P} {r}, MissingOriginValidationInWebSockets m r → OriginValidationError m.origin r
) :=
CWE.WebSocketOrigin.to_346

theorem case_1385_346_without_websocket : (
open CWE CWE.WebSocketOrigin in OriginValidationError (observation false true none).origin () ∧ ¬ MissingOriginValidationInWebSockets (observation false true none) ()
) :=
CWE.WebSocketOrigin.non_websocket

end VulnologyTests.Proofs.WebsocketOrigin
