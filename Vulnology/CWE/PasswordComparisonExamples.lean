import Vulnology.CWE.PasswordComparison
import Vulnology.CWE.ClientTrustModel

namespace CWE.PasswordComparison.Examples

inductive Origin where | word | candidate | reference deriving DecidableEq

/-- Component and account identifiers are opaque. The recorded equality is
independent of the origins of its two arguments. -/
def checked : Receipt Bool Bool Origin :=
  ⟨false,true,true,.word,[⟨false,.word,.candidate⟩],some (false,true,.candidate),
   some ⟨true,true,.reference⟩,some ⟨true,true,.candidate,.reference,true,.inboundAuthentication⟩⟩

def localCheck : Receipt Bool Bool Origin :=
  {checked with derivations := [⟨true,.word,.candidate⟩], sent := some (false,true,.word)}

theorem boundaries : UseOfPasswordHashInsteadOfPasswordForAuthentication checked ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication localCheck ∧ localCheck.pattern .verifier ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with verifier := false} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with sent := some (true,false,.candidate)} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with reference := some ⟨true,false,.reference⟩} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with compared := none} := by decide

def compare (left right : Origin) (equal : Bool) (purpose : CredentialPurpose) : Receipt Bool Bool Origin :=
  {checked with compared := some ⟨true,true,left,right,equal,purpose⟩}

theorem actual_operands : UseOfPasswordHashInsteadOfPasswordForAuthentication (compare .reference .candidate false .inboundAuthentication) ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication (compare .word .reference true .inboundAuthentication) ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication (compare .candidate .reference true .cryptographicOperation) := by decide

theorem separate_origins :
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with derivations := [⟨false,.reference,.candidate⟩]} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with derivations := [⟨false,.word,.word⟩]} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with sent := none} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication {checked with reference := some ⟨false,true,.reference⟩} ∧
    ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication
      {checked with compared := some ⟨true,false,.candidate,.reference,true,.inboundAuthentication⟩} := by decide

def rejected : Authentication Unit Bool Unit :=
  ⟨fun _ => True,fun _ => True,fun _ => True,fun _ => some true,fun _ => (),fun _ _ _ => False,fun _ => some false⟩

theorem refused_identity : UseOfPasswordHashInsteadOfPasswordForAuthentication (compare .candidate .reference false .inboundAuthentication) ∧
    ¬ WeakAuthentication rejected () := by
  refine ⟨by decide,?_⟩
  intro bad
  cases (weakAuthentication_iff_unsupported_acceptance.mp bad).2.1

theorem independent_gate (m : ClientTrust Unit F V A)
    (guard : m.security.effect () (m.security.input.actual ()) → m.security.permitted () (m.security.input.actual ())) :
    UseOfPasswordHashInsteadOfPasswordForAuthentication checked ∧ ¬ ClientSideEnforcementOfServerSideSecurity m () :=
  ⟨boundaries.1,independentlyEnforcedServerProtection_excludes_clientSideEnforcement guard⟩

end CWE.PasswordComparison.Examples
