import Vulnology.CWE.CommentInformation
import Vulnology.CWE.FileInformation

namespace CWE

def SourceInformation.comments (m : SourceInformation R A I Actor) (member : A → C → Prop)
    (conveys : C → I → Prop) : CommentInformation R A C I :=
  ⟨m.files.content, m.source, member, conveys⟩

/-- The same file must actually be provided to an actor for whom source access
was independently marked unintended. No read or publication follows from text alone. -/
theorem source_comment_with_unintended_access (m : SourceInformation R A I Actor)
    (member : A → C → Prop) (conveys : C → I → Prop) (r : R)
    (provided : ∀ a c i, m.files.content.SensitiveAt r a i → member a c → conveys c i →
      ∃ actor, m.intendedSourceAccess actor a = some false ∧ m.providesSource r a actor)
    (bad : InclusionOfSensitiveInformationInSourceCodeComments (m.comments member conveys) r) :
    SensitiveInformationInSource m r := by
  obtain ⟨a, c, i, content, source, comment, says⟩ := bad
  obtain ⟨actor, intent, access⟩ := provided a c i content comment says
  exact ⟨a, i, actor, content, source, intent, access⟩

theorem unpublished_comment_boundary : ∃ m : SourceInformation Unit Unit Unit Unit,
    InclusionOfSensitiveInformationInSourceCodeComments (m.comments (fun _ (_ : Unit) => True) (fun _ _ => True)) () ∧
    ¬ SensitiveInformationInSource m () := by
  let info : InformationContent Unit Unit Unit := ⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ => True⟩
  let files : FileInformation Unit Unit Unit Unit := ⟨info, fun _ _ => True, fun _ _ _ => False,
    fun _ _ => some false, fun _ _ => some false, fun _ _ _ _ => False⟩
  let m : SourceInformation Unit Unit Unit Unit := ⟨files, fun _ => True, fun _ _ => some false,
    fun _ _ _ => False, fun _ _ => False⟩
  refine ⟨m, ⟨(), (), (), ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, access⟩
  exact access

end CWE
