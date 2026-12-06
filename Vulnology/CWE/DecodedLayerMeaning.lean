import Vulnology.CWE.UrlDecodingRuntime
import Vulnology.Mod.RepresentationTransformation

namespace CWE.UrlDecodingRuntime

open UrlByteCodec

def terminalCoding (execution : Execution) (terminal : Nat → Nat → Dialect → Prop) :
    CodingTransformation Event (List Nat) (List Nat) (List Nat) where
  direction := .decode
  representation := {
    transformation := { (model execution).decoding with
      inScope := fun event => event ∈ execution.events ∧ ∃ index prior,
        event.source = .decoded index ∧ execution.events[index]? = some prior ∧ index < event.occurrence ∧
        prior.origin = event.origin ∧ prior.layer = event.layer ∧ prior.dialect = event.dialect ∧
        prior.output = event.input ∧ terminal prior.origin prior.layer prior.dialect }
    sourceMeaning := fun _ bytes meaning => meaning = bytes
    targetMeaning := fun _ bytes meaning => meaning = bytes }

theorem repeatedDecoding_changesTerminalMeaning {execution origin first second terminal}
    (repeated : DoubleDecodingOfSameData (model execution) origin)
    (trace : execution.events = [first, second])
    (linked : second.source = .decoded 0) (later : 0 < second.occurrence)
    (consumed : first.output = second.input)
    (complete : terminal origin first.layer first.dialect)
    (changed : second.input ≠ second.output) :
    ImproperEncodingOrDecoding (terminalCoding execution terminal) second := by
  obtain ⟨a, b, distinct, scopedA, scopedB, _, _, fromA, fromB, layer, dialect⟩ := repeated
  change a ∈ execution.events at scopedA
  change b ∈ execution.events at scopedB
  change a.origin = origin at fromA
  change b.origin = origin at fromB
  change a.layer = b.layer at layer
  change a.dialect = b.dialect at dialect
  have same : first.origin = origin ∧ second.origin = origin ∧
      first.layer = second.layer ∧ first.dialect = second.dialect := by
    simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at scopedA scopedB
    rcases scopedA with rfl | rfl <;> rcases scopedB with rfl | rfl
    · exact (distinct rfl).elim
    · exact ⟨fromA, fromB, layer, dialect⟩
    · exact ⟨fromB, fromA, layer.symm, dialect.symm⟩
    · exact (distinct rfl).elim
  have member : second ∈ execution.events := by simp [trace]
  apply lostMeaning_implies_nonEquivalentTransformation (meaning := second.input)
  · exact ⟨member, 0, first, linked, by simp [trace], later, same.1.trans same.2.1.symm,
      same.2.2.1, same.2.2.2, consumed, same.1.symm ▸ complete⟩
  · exact ⟨member, rfl, rfl⟩
  · rfl
  · exact changed

theorem unchangedTerminalBytes_exclude_meaningLoss {execution terminal event}
    (unchanged : event.input = event.output) :
    ¬ ImproperEncodingOrDecoding (terminalCoding execution terminal) event := by
  rintro ⟨_, _, differs⟩
  apply differs
  intro meaning
  change meaning = event.input ↔ meaning = event.output
  rw [unchanged]

end CWE.UrlDecodingRuntime
