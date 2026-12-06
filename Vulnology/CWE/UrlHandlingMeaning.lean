import Vulnology.CWE.UrlHandlingRuntime
import Vulnology.Mod.RepresentationTransformation

namespace CWE.UrlHandlingRuntime

open UrlByteCodec

def Output.completedDecoding (output : Output) : Prop :=
  ∃ execution last, output.decoding = some execution ∧ execution.failure = none ∧
    execution.events.getLast? = some last ∧ output.outcome = .value last.output

def coding (dialect : Dialect) (plan : Plan) :
    CodingTransformation Request (Option (List Nat)) Output (List Nat) where
  direction := .decode
  representation := {
    transformation := {
      inScope := fun request => request.bytes.isSome = true
      input := Request.bytes
      output := evaluate plan
      performed := fun request source output =>
        source = request.bytes ∧ output = evaluate plan request ∧ output.completedDecoding
      required := fun request output => output.outcome = approvedOutcome dialect request.bytes }
    sourceMeaning := fun _ source bytes => approvedOutcome dialect source = .value bytes
    targetMeaning := fun _ output bytes => output.outcome = .value bytes }

theorem wrongHandling_changesDecodedMeaning {dialect plan request bytes}
    (wrong : ImproperHandlingOfUrlEncoding (model dialect (evaluate plan)) request)
    (approved : approvedOutcome dialect request.bytes = .value bytes)
    (completed : (evaluate plan request).completedDecoding) :
    ImproperEncodingOrDecoding (coding dialect plan) request := by
  obtain ⟨_, received, _, output, produced, differs⟩ := wrong
  change output = evaluate plan request at produced
  subst output
  apply lostMeaning_implies_nonEquivalentTransformation (meaning := bytes)
  · exact received.2
  · exact ⟨rfl, rfl, completed⟩
  · exact approved
  · exact fun same => differs (same.trans approved.symm)

theorem noCompletedDecoding_excludes_codingError {dialect plan request}
    (absent : ¬ (evaluate plan request).completedDecoding) :
    ¬ ImproperEncodingOrDecoding (coding dialect plan) request :=
  fun wrong => absent wrong.2.1.2.2

end CWE.UrlHandlingRuntime
