import Vulnology.Theories.Material
import Vulnology.Theories.Provenance
import VulnologyTests.Assert

/-! Native Lean 4 material-unicode, provenance, and soundness-rejection corpus tests. -/
namespace MaterialUnicode

def labels : List String := material% r#"["\uD800\uDC00","\udbff\uDFFF","\uD83C\uDF19","\u96ea","\\ud800\\udc00","a\"b\\c","\u0000\u0000","a\"\uD83C\uDF19\\\uD800\uDC00"]"#
def fields := material_json% r#"{"\uD83C\uDF19":"\uD83D\uDE42","\u0022":"\u005c"}"#

theorem values : labels.map (fun s => s.toList.map Char.toNat) =
    [[0x10000], [0x10ffff], [0x1f319], [0x96ea], (r#"\ud800\udc00"#.toList.map Char.toNat),
     [97,34,98,92,99], [0,0], [97,34,0x1f319,92,0x10000]] := by decide

theorem keys : fields.getObjVal? "🌙" = .ok (.str "🙂") ∧ fields.getObjVal? "\"" = .ok (.str "\\") := by
  constructor <;> rfl

#check_failure (material% r#""\uD800""# : String)
#check_failure (material% r#""\uDC00""# : String)
#check_failure (material% r#""\uD800\u0041""# : String)
#check_failure (material_json% r#"{"\ud800\udc0": 1}"#)
#check_failure (material% r#""\uD800\\uDC00""# : String)
#check_failure (material% r#""\ud800\ud80g""# : String)

end MaterialUnicode

/- An LLM-proposed model. References are opaque IDs, not file paths to load. -/
namespace ModeledLedger

/-- The model interprets the authorization record as a limit of 100. -/
@[source_ref "capture:authorization"]
def authorized : Nat := 100

/-- The model treats both entries as distinct successful debits for this authorization,
    with no reversal. This interpretation must be checked against the records. -/
@[source_ref "capture:debit-1" "capture:debit-2"]
def appliedDebits : List Nat := [60, 60]

def ExceedsAuthorization : Prop := authorized < appliedDebits.sum

theorem overcharge : ExceedsAuthorization := by unfold ExceedsAuthorization; decide

/-- A general model theorem whose premises remain visible in its type. -/
theorem overcharge_if (limit first second : Nat)
    (hlimit : limit < first + second) :
    limit < ([first, second] : List Nat).sum := by
  simpa using hlimit

end ModeledLedger

namespace VulnologyTests.Corpus.Evidence

expect_proof_error
example : (
0 = 1
) :=
by rfl

expect_sorry
example : (
False
) :=
by sorry

theorem check_material_unicode : (
MaterialUnicode.labels[2]? ≠ MaterialUnicode.labels[6]? ∧ MaterialUnicode.fields.getObjVal? "🌙" = .ok (.str "🙂")
) :=
⟨by decide, MaterialUnicode.keys.1⟩

theorem check_modeled_ledger : (
ModeledLedger.ExceedsAuthorization
) :=
ModeledLedger.overcharge

expect_proof_error
example : (
ModeledLedger.authorized ≥ ModeledLedger.appliedDebits.sum
) :=
by decide

end VulnologyTests.Corpus.Evidence
