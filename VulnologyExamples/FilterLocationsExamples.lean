import Vulnology.Mod.SpecialElementFiltering
import Vulnology.CWE.CWE797AbsolutePositionFiltering

namespace CWE.FilterLocationExamples

open NeutralizationExamples FilteringExamples

def stripPositions (positions : List Nat) (wire : Wire) : Wire :=
  wire.filter (fun item => keepData item || decide (item.2 ∉ positions))

def stripAtEnd (offsets : List Int) (wire : Wire) : Wire :=
  wire.filter (fun item => keepData item || decide ((item.2 : Int) - (wire.length : Int) ∉ offsets))

abbrev atLocations (locations : FilterLocations (List Symbol)) (render : Wire → Wire) :
    LocatedFiltering (List Symbol) Wire (List (List Nat)) Nat Symbol where
  instances := FilteringExamples.instances render
  position := fun _ occurrence => occurrence
  locations := locations

abbrev absolute (positions : List Nat) := atLocations (.absolute positions) (stripPositions positions)
abbrev relativeToEnd (offsets : List Int) := atLocations (.relative List.length offsets) (stripAtEnd offsets)

theorem absolute_obeys_selection (positions : List Nat) (input : List Symbol) :
    (absolute positions).ObeysLocations input (stripPositions positions input.zipIdx) := by
  rintro occurrence element original required
  have same : element = Symbol.separator := required
  subst element
  change (Symbol.separator, occurrence) ∈ input.zipIdx at original
  change (Symbol.separator, occurrence) ∈ stripPositions positions input.zipIdx ↔ ¬ occurrence ∈ positions
  simp [stripPositions, keepData, original]

theorem relative_obeys_selection (offsets : List Int) (input : List Symbol) :
    (relativeToEnd offsets).ObeysLocations input (stripAtEnd offsets input.zipIdx) := by
  rintro occurrence element original required
  have same : element = Symbol.separator := required
  subst element
  change (Symbol.separator, occurrence) ∈ input.zipIdx at original
  change (Symbol.separator, occurrence) ∈ stripAtEnd offsets input.zipIdx ↔
    ¬ (occurrence : Int) - (input.length : Int) ∈ offsets
  simp [stripAtEnd, keepData, original]

theorem first_position_misses_remaining : AbsolutePositionFiltering (absolute [0]) pair := by
  refine ⟨⟨trivial, trivial, [(.separator, 1)],
    ⟨⟨trivial, rfl, some [[], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩,
    absolute_obeys_selection [0] pair, 1, .separator, ⟨by decide, by decide, rfl⟩, ?_⟩, [0], rfl⟩
  change ¬ (1 : Nat) ∈ [0]
  decide

abbrev separated : List Symbol := [.separator, .literal 7, .separator]

theorem end_marker_misses_first : MarkerRelativeFiltering (relativeToEnd [-1]) separated := by
  refine ⟨⟨trivial, trivial, [(.separator, 0), (.literal 7, 1)],
    ⟨⟨trivial, rfl, some [[], [7]], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩,
    relative_obeys_selection [-1] separated, 0, .separator, ⟨by decide, by decide, rfl⟩, ?_⟩,
    List.length, [-1], rfl⟩
  change ¬ (0 : Int) - 3 ∈ [-1]
  decide

theorem only_last_instance_filtered :
    OnlyOneInstanceFiltered (relativeToEnd [-1]).instances separated := by
  rcases end_marker_misses_first.1 with ⟨scope, received, wire, incomplete, _, _⟩
  have actual : wire = [(.separator, 0), (.literal 7, 1)] := incomplete.2.1
  subst wire
  refine ⟨scope, received, _, incomplete, .separator, 2, ⟨by decide, by decide⟩,
    ⟨0, by decide, by decide, rfl⟩, ?_⟩
  intro other gone
  have original : (Symbol.separator, other) ∈ separated.zipIdx := gone.1
  change (Symbol.separator, other) ∈ [(Symbol.separator, 0), (.literal 7, 1), (.separator, 2)] at original
  have which : other = 0 ∨ other = 2 := by simpa using original
  rcases which with rfl | last
  · exact False.elim (gone.2 (by decide))
  · exact last

theorem first_position_is_not_marker_relative : ¬ MarkerRelativeFiltering (absolute [0]) pair := by
  rintro ⟨_, marker, offsets, wrong⟩
  cases wrong

theorem end_marker_is_not_absolute : ¬ AbsolutePositionFiltering (relativeToEnd [-1]) separated := by
  rintro ⟨_, positions, wrong⟩
  cases wrong

abbrev wrongRule := { absolute [0] with locations := FilterLocations.absolute [1] }

theorem location_label_cannot_replace_actual_effect : ¬ LocationLimitedFiltering wrongRule pair := by
  rintro ⟨_, _, wire, ⟨_, applied, _⟩, obeys, _⟩
  have actual : wire = [(.separator, 1)] := applied
  subst wire
  have required : wrongRule.instances.mustRemove pair Symbol.separator := rfl
  have present := (obeys 0 .separator (by decide) required).mpr (by decide : ¬ (0 : Nat) ∈ [1])
  exact (by decide : ¬ (Symbol.separator, 0) ∈ [(Symbol.separator, 1)]) present

abbrev selectedFirst := atLocations (.selected (fun _ position => decide (position = 0))) (stripPositions [0])

theorem selected_test_obeys_selection (input : List Symbol) :
    selectedFirst.ObeysLocations input (stripPositions [0] input.zipIdx) := by
  rintro occurrence element original required
  have same : element = Symbol.separator := required
  subst element
  change (Symbol.separator, occurrence) ∈ input.zipIdx at original
  change (Symbol.separator, occurrence) ∈ stripPositions [0] input.zipIdx ↔
    ¬ decide (occurrence = 0) = true
  simp [stripPositions, keepData, original]

theorem selected_test_can_limit_filtering : LocationLimitedFiltering selectedFirst pair := by
  exact ⟨trivial, trivial, [(.separator, 1)],
    ⟨⟨trivial, rfl, some [[], []], rfl, by decide, rfl, by decide⟩, rfl, by decide⟩,
    selected_test_obeys_selection pair, 1, .separator, ⟨by decide, by decide, rfl⟩,
    (by decide : ¬ decide ((1 : Nat) = 0) = true)⟩

abbrev allSelected := atLocations (.selected (fun _ _ => true)) id

theorem broad_selection_does_not_make_a_location_defect :
    ImproperSpecialElementFiltering allSelected.instances.filtering pair ∧
      ¬ LocationLimitedFiltering allSelected pair := by
  refine ⟨incompleteFiltering_implies_improperFiltering
    (incompleteInstances_imply_incompleteFiltering unchanged_instances_are_incomplete), ?_⟩
  apply allRequiredLocationsCovered_excludes_locationLimitedFiltering
  intro _ _ _ _
  rfl

theorem complete_filter_excludes_all_location_rules
    (locations : FilterLocations (List Symbol)) (input : List Symbol) :
    ¬ LocationLimitedFiltering (atLocations locations stripAll) input :=
  fun h => (complete_filter_excludes_all_subtypes input).2.1
    (locationLimitedFiltering_implies_incompleteInstances h)

theorem complete_filter_excludes_location_subtypes
    (locations : FilterLocations (List Symbol)) (input : List Symbol) :
    ¬ MarkerRelativeFiltering (atLocations locations stripAll) input ∧
      ¬ AbsolutePositionFiltering (atLocations locations stripAll) input :=
  ⟨fun h => complete_filter_excludes_all_location_rules locations input h.1,
    fun h => complete_filter_excludes_all_location_rules locations input h.1⟩

end CWE.FilterLocationExamples
