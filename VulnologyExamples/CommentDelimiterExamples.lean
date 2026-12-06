import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE151CommentDelimiters

/-! A token protocol with # comments extending to message end and non-nested
/* ... */ comments. Unclosed block comments reject parsing. These rules do not
certify an external language; literal tokens do not start or end a comment. -/
namespace CWE.CommentDelimiterExamples

structure Run where
  outcome : Option (List Nat)
  uses : List (SyntaxUse Nat (CommentEffect Nat))

def addData (value : Nat) (rest : Run) : Run :=
  { rest with outcome := rest.outcome.map (value :: ·) }

def record (start : Nat) (effect : CommentEffect Nat) (rest : Run) : Run :=
  { rest with uses := ⟨⟨[47, 42], start⟩, effect⟩ :: rest.uses }

mutual
  def parseFrom (offset : Nat) : List (SyntaxToken Nat) → Run
    | [] => ⟨some [], []⟩
    | .literal value :: rest => addData value (parseFrom (offset + 1) rest)
    | .syntax 35 :: rest =>
      ⟨some [], [⟨⟨[35], offset⟩, .suppressed (rest.map SyntaxToken.value)⟩]⟩
    | .syntax 47 :: .syntax 42 :: rest => blockFrom (offset + 2) offset [] rest
    | .syntax value :: rest => addData value (parseFrom (offset + 1) rest)

  def blockFrom (offset start : Nat) (body : List Nat) : List (SyntaxToken Nat) → Run
    | [] => record start (.malformed body.reverse) ⟨none, []⟩
    | .syntax 42 :: .syntax 47 :: rest =>
      record start (.suppressed body.reverse) (parseFrom (offset + 2) rest)
    | token :: rest => blockFrom (offset + 1) start (token.value :: body) rest
end

def parse := parseFrom 0

def observe (wire : List (SyntaxToken Nat)) : SyntaxObservation Nat (CommentEffect Nat) :=
  ⟨(parse wire).uses, wire.length⟩

abbrev elements (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) (List Nat) where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = (parse wire).outcome
    acceptable := fun input meaning => meaning = input }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (parse wire).uses ≠ []
  intended := fun input outcome => outcome = some input

def model (render : List Nat → List (SyntaxToken Nat)) :
    CommentDelimiters (List Nat) (List (SyntaxToken Nat)) (List Nat) Nat where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = (parse wire).outcome ∧ observation = observe wire }
  mustNeutralize := fun _ _ => True

theorem quoted_parse (input : List Nat) (offset : Nat) :
    parseFrom offset (SyntaxToken.quoted input) = ⟨some input, []⟩ := by
  induction input generalizing offset with
  | nil => rfl
  | cons value rest ih =>
    change addData value (parseFrom (offset + 1) (SyntaxToken.quoted rest)) = _
    rw [ih]
    rfl

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements SyntaxToken.quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (congrArg Run.outcome (quoted_parse input 0))

theorem quoted_all_safe (input) :
    ¬ ImproperCommentDelimiterNeutralization (model SyntaxToken.quoted) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements input)

theorem exposes {input} (use : SyntaxUse Nat (CommentEffect Nat))
    (present : use ∈ (observe (SyntaxToken.raw input)).uses)
    (valid : use.fragment.Valid (observe (SyntaxToken.raw input)).extent)
    (special : (parse (SyntaxToken.raw input)).uses ≠ [])
    (changed : (parse (SyntaxToken.raw input)).outcome ≠ some input) :
    ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) input :=
  ⟨trivial, trivial, SyntaxToken.raw input, (parse (SyntaxToken.raw input)).outcome,
    observe (SyntaxToken.raw input), ⟨rfl, special, rfl, changed⟩,
    ⟨rfl, rfl, rfl⟩, use, present, valid, trivial⟩

theorem line_comment_changes :
    ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 35, 8, 9] := by
  apply exposes ⟨⟨[35], 1⟩, .suppressed [8, 9]⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem block_comment_changes :
    ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 47, 42, 8, 42, 47, 9] := by
  apply exposes ⟨⟨[47, 42], 1⟩, .suppressed [8]⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem unclosed_comment_changes :
    ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 47, 42, 8] := by
  apply exposes ⟨⟨[47, 42], 1⟩, .malformed [8]⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem empty_comment_changes :
    ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [47, 42, 42, 47] := by
  apply exposes ⟨⟨[47, 42], 0⟩, .suppressed []⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem block_keeps_following_data :
    (parse (SyntaxToken.raw [7, 47, 42, 8, 42, 47, 9])).outcome = some [7, 9] := rfl

theorem unclosed_rejects : (parse (SyntaxToken.raw [7, 47, 42, 8])).outcome = none := rfl

theorem ordinary_slash_not_comment :
    ¬ ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [47, 7] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, _, produced, special, _⟩
  subst wire
  exact special rfl

theorem wrong_suppressed_body_not_observed :
    (⟨⟨[35], 1⟩, .suppressed [9]⟩ : SyntaxUse Nat (CommentEffect Nat)) ∉
      (observe (SyntaxToken.raw [7, 35, 8, 9])).uses := by decide

abbrev permitted := { model SyntaxToken.raw with mustNeutralize := fun _ _ => False }

theorem permitted_comments_not_a_failure (input) : ¬ ImproperCommentDelimiterNeutralization permitted input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, required⟩
  exact required

abbrev missingObservation := { model SyntaxToken.raw with observed := {
  elements := elements SyntaxToken.raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ ImproperCommentDelimiterNeutralization missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

end CWE.CommentDelimiterExamples
