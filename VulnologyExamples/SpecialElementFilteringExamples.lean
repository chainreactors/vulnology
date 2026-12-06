import VulnologyExamples.NeutralizationExamples
import Vulnology.CWE.CWE793OnlyOneInstanceFiltered

namespace CWE.FilteringExamples

open NeutralizationExamples

abbrev Wire := List (Symbol × Nat)

def literalValue : Symbol → Option Nat
  | .literal value => some value
  | .separator => none

def payload (input : List Symbol) : List Nat := input.filterMap literalValue

def keepData (item : Symbol × Nat) : Bool :=
  match item.1 with
  | .literal _ => true
  | .separator => false

def stripAll (wire : Wire) : Wire := wire.filter keepData
def stripOne (wire : Wire) : Wire := wire.eraseP (fun item => !keepData item)
def stripTwo (wire : Wire) : Wire := stripOne (stripOne wire)

abbrev filtering (render : Wire → Wire) : SpecialElementFiltering (List Symbol) Wire (List (List Nat)) where
  elements := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => wire = render input.zipIdx
      interpret := fun wire outcome => outcome = some (parse (wire.map Prod.fst))
      acceptable := fun input meaning => meaning = [payload input] }
    received := fun _ => True
    externallyInfluenced := fun _ => True
    constructed := fun _ => True
    special := fun _ wire => Symbol.separator ∈ wire.map Prod.fst
    intended := fun input outcome => outcome = some [payload input] }
  source := List.zipIdx
  mustFilter := fun _ => True
  applied := fun _ source output => output = render source
  forwarded := fun input output => output = render input.zipIdx

abbrev instances (render : Wire → Wire) : FilteringInstances (List Symbol) Wire (List (List Nat)) Nat Symbol where
  filtering := filtering render
  occurs := fun wire occurrence element => (element, occurrence) ∈ wire
  mustRemove := fun _ element => element = .separator
  occurrenceSpecial := by
    rintro input wire occurrence element rfl present
    exact List.mem_map_of_mem present

abbrev pair : List Symbol := [.separator, .separator]
abbrev triple : List Symbol := [.separator, .separator, .separator]

theorem first_pair_incomplete : (filtering stripOne).IncompleteAt pair [(.separator, 1)] := by
  exact ⟨⟨trivial, rfl, some [[], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩

theorem exactly_one_filtered : OnlyOneInstanceFiltered (instances stripOne) pair := by
  refine ⟨trivial, trivial, [(.separator, 1)], first_pair_incomplete, .separator, 0,
    ⟨by decide, by decide⟩, ⟨1, by decide, by decide, rfl⟩, ?_⟩
  intro other gone
  have original : (Symbol.separator, other) ∈ [(Symbol.separator, 0), (Symbol.separator, 1)] := gone.1
  have which : other = 0 ∨ other = 1 := by simpa using original
  rcases which with rfl | rfl
  · rfl
  · exact False.elim (gone.2 (by decide))

theorem some_instances_filtered : PartialMultipleInstanceFiltering (instances stripOne) pair :=
  onlyOneFiltered_implies_partialMultipleInstances exactly_one_filtered

theorem original_instance_survives : IncompleteInstanceFiltering (instances stripOne) pair :=
  partialMultipleInstances_imply_incompleteInstances some_instances_filtered

theorem source_filtering_incomplete : IncompleteSpecialElementFiltering (filtering stripOne) pair :=
  incompleteInstances_imply_incompleteFiltering original_instance_survives

theorem filtering_is_improper : ImproperSpecialElementFiltering (filtering stripOne) pair :=
  incompleteFiltering_implies_improperFiltering source_filtering_incomplete

theorem filtering_changes_interpretation : ImproperSpecialElementNeutralization (filtering stripOne).elements pair :=
  improperFiltering_implies_improperSpecialElementNeutralization filtering_is_improper

theorem two_filtered_one_remains : PartialMultipleInstanceFiltering (instances stripTwo) triple := by
  exact ⟨trivial, trivial, [(.separator, 2)],
    ⟨⟨trivial, rfl, some [[], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩,
    .separator, 0, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide, rfl⟩⟩

theorem two_filtered_is_not_only_one : ¬ OnlyOneInstanceFiltered (instances stripTwo) triple := by
  rintro ⟨_, _, wire, ⟨_, applied, _⟩, element, removed, _, ⟨_, left⟩, unique⟩
  have actual : wire = [(.separator, 2)] := applied
  subst wire
  have required : element = Symbol.separator := left.2.2
  subst element
  have first := unique 0 ⟨by decide, by decide⟩
  have second := unique 1 ⟨by decide, by decide⟩
  omega

theorem separated_instances_also_incomplete :
    PartialMultipleInstanceFiltering (instances stripOne) [.separator, .literal 7, .separator] := by
  exact ⟨trivial, trivial, [(.literal 7, 1), (.separator, 2)],
    ⟨⟨trivial, rfl, some [[7], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩,
    .separator, 0, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide, rfl⟩⟩

abbrev absentFilter := { filtering id with applied := fun _ _ _ => False }

theorem missing_filter_is_improper : ImproperSpecialElementFiltering absentFilter pair := by
  exact ⟨trivial, trivial, [(.separator, 0), (.separator, 1)], trivial, rfl,
    some [[], [], []], rfl, by decide, rfl, by decide⟩

theorem missing_filter_is_not_incomplete : ¬ IncompleteSpecialElementFiltering absentFilter pair :=
  absentFiltering_excludes_incompleteFiltering (fun _ => id)

abbrev unsent := { filtering stripOne with forwarded := fun _ _ => False }

theorem unsent_result_is_not_a_filtering_boundary_defect : ¬ ImproperSpecialElementFiltering unsent pair := by
  rintro ⟨_, _, _, _, forwarded, _⟩
  exact forwarded

theorem unchanged_instances_are_incomplete : IncompleteInstanceFiltering (instances id) pair := by
  exact ⟨trivial, trivial, pair.zipIdx,
    ⟨⟨trivial, rfl, some [[], [], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩,
    0, .separator, by decide, by decide, rfl⟩

theorem unchanged_instances_are_not_partial_filtering :
    ¬ PartialMultipleInstanceFiltering (instances id) pair := by
  rintro ⟨_, _, wire, ⟨_, applied, _⟩, _, _, _, gone, _⟩
  have actual : wire = pair.zipIdx := applied
  subst wire
  exact gone.2 gone.1

def recreate (_ : Wire) : Wire := [(.separator, 99)]

theorem newly_created_syntax_is_incomplete : IncompleteSpecialElementFiltering (filtering recreate) pair := by
  exact ⟨trivial, trivial, [(.separator, 99)],
    ⟨trivial, rfl, some [[], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩

theorem newly_created_syntax_is_not_a_surviving_instance :
    ¬ IncompleteInstanceFiltering (instances recreate) pair := by
  rintro ⟨_, _, wire, ⟨_, applied, _⟩, occurrence, element, original, remaining, _⟩
  have actual : wire = [(.separator, 99)] := applied
  subst wire
  have identity : occurrence = 99 := by
    change (element, occurrence) ∈ [(Symbol.separator, 99)] at remaining
    simpa using congrArg Prod.snd (List.mem_singleton.mp remaining)
  subst occurrence
  have impossible : ¬ (element, 99) ∈ [(Symbol.separator, 0), (Symbol.separator, 1)] := by simp
  exact impossible original

theorem one_available_instance_is_completely_filtered :
    ¬ ImproperSpecialElementFiltering (filtering stripOne) [.separator] := by
  rintro ⟨_, _, wire, _, _, outcome, produced, _, interpreted, wrong⟩
  have actual : wire = [] := produced
  subst wire
  have meaning : outcome = some [[]] := interpreted
  subst outcome
  exact wrong rfl

theorem stripAll_removes_separator (wire : Wire) (occurrence : Nat) :
    ¬ (Symbol.separator, occurrence) ∈ stripAll wire := by
  simp [stripAll, keepData]

theorem stripAll_preserves_payload (wire : Wire) :
    parse ((stripAll wire).map Prod.fst) = [payload (wire.map Prod.fst)] := by
  induction wire with
  | nil => rfl
  | cons item tail ih =>
    rcases item with ⟨symbol, occurrence⟩
    cases symbol with
    | separator => simpa [stripAll, keepData, payload, literalValue] using ih
    | literal value =>
      simp only [stripAll, List.filter_cons, keepData, Bool.true_eq, ↓reduceIte,
        List.map_cons, parse, payload, List.filterMap_cons, literalValue]
      change (match parse ((stripAll tail).map Prod.fst) with
        | [] => [[value]]
        | first :: following => (value :: first) :: following) =
          [value :: payload (tail.map Prod.fst)]
      rw [ih]

theorem complete_filter_all_inputs_safe (input : List Symbol) :
    ¬ ImproperSpecialElementFiltering (filtering stripAll) input := by
  apply safeForwardedInterpretations_exclude_improperFiltering
  rintro current wire outcome _ _ _ rfl rfl
  change some (parse ((stripAll current.zipIdx).map Prod.fst)) = some [payload current]
  rw [stripAll_preserves_payload]
  simp

theorem complete_filter_excludes_all_subtypes (input : List Symbol) :
    ¬ IncompleteSpecialElementFiltering (filtering stripAll) input ∧
      ¬ IncompleteInstanceFiltering (instances stripAll) input ∧
        ¬ PartialMultipleInstanceFiltering (instances stripAll) input ∧
          ¬ OnlyOneInstanceFiltered (instances stripAll) input := by
  have noIncomplete : ¬ IncompleteSpecialElementFiltering (filtering stripAll) input :=
    fun h => complete_filter_all_inputs_safe input (incompleteFiltering_implies_improperFiltering h)
  have noInstances : ¬ IncompleteInstanceFiltering (instances stripAll) input :=
    fun h => noIncomplete (incompleteInstances_imply_incompleteFiltering h)
  have noPartial : ¬ PartialMultipleInstanceFiltering (instances stripAll) input :=
    fun h => noInstances (partialMultipleInstances_imply_incompleteInstances h)
  exact ⟨noIncomplete, noInstances, noPartial,
    fun h => noPartial (onlyOneFiltered_implies_partialMultipleInstances h)⟩

end CWE.FilteringExamples
