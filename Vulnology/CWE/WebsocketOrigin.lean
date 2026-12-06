import Vulnology.CWE.CommunicationOrigin

namespace CWE.WebSocketOrigin

structure Model (Receipt Peer : Type) where
  websocket : Receipt → Prop
  origin : OriginValidation Receipt Peer

end CWE.WebSocketOrigin
namespace CWE

def MissingOriginValidationInWebSockets {R P : Type} (m : WebSocketOrigin.Model R P) (r : R) : Prop :=
  m.websocket r ∧ OriginValidationError m.origin r

namespace WebSocketOrigin

theorem to_346 {R P : Type} {m : Model R P} {r : R} (bad : MissingOriginValidationInWebSockets m r) :
    OriginValidationError m.origin r := bad.2

def observation (socket valid : Bool) (check : Option Bool) : Model Unit Unit :=
  ⟨fun _ => socket, ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => check⟩,
    fun _ => (), fun _ _ => valid⟩⟩

theorem observation_iff (socket valid : Bool) (check : Option Bool) :
    MissingOriginValidationInWebSockets (observation socket valid check) () ↔ socket ∧ check ≠ some valid := by
  cases socket <;> cases valid <;> rcases check with _ | (_ | _) <;> simp [MissingOriginValidationInWebSockets, observation,
      OriginValidationError, OriginValidation.validation, InputValidation.Applies, InputValidation.Correct,
      Decision.Correct, Decision.Agrees]

theorem non_websocket : OriginValidationError (observation false true none).origin () ∧
    ¬ MissingOriginValidationInWebSockets (observation false true none) () :=
  ⟨⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩, fun h => Bool.noConfusion h.1⟩

theorem sound_header {R P : Type} {m : Model R P} {r : R} (valid : Bool)
    (decision : m.origin.site.check r = some valid) (bound : valid = true ↔ m.origin.validSource r (m.origin.source r)) :
    ¬ MissingOriginValidationInWebSockets m r :=
  fun bad => bad.2.2 ⟨valid, decision, bound⟩

end WebSocketOrigin
end CWE
