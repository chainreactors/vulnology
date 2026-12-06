import Vulnology.Theories.Material
import Vulnology.Mod.CommentStyle
import Vulnology.CWE.SourceCommentSpans

namespace CWE.Conventions.CommentStyle
namespace Source

structure Policy where
  format : String
  scope : String
  language : String
  allowed : List String
  opening_prefix : Option String
  deriving Lean.FromJson

private def parseForm (name : String) : Except Error Form :=
  match name with
  | "line" => pure .line
  | "block" => pure .block
  | "doc-block" => pure .docBlock
  | _ => throw (.unknownForm name)

def Policy.approved (policy : Policy) (file : File) : Except Error Standard := do
  if policy.format != "witness-comment-style-policy/1" then throw (.wrongFormat policy.format)
  if policy.scope.isEmpty || policy.scope != file.scope then throw (.wrongScope policy.scope)
  if !allowedLanguage file.language || policy.language != file.language then throw (.wrongLanguage policy.language)
  let allowed ← policy.allowed.mapM parseForm
  if !decide allowed.Nodup then throw .invalidPolicy
  if !policy.opening_prefix.all (fun text => !text.isEmpty && text.toList.all (fun c => c != '\n' && c != '\r')) then
    throw .invalidPolicy
  return ⟨policy.scope, policy.language, allowed, policy.opening_prefix⟩

def assess (policy : Policy) (report : Report) (file : File) : Except Error (Assessment Inventory Nat Unit) := do
  let standard ← policy.approved file
  let inventory ← report.bind file
  return ⟨inventory, .sourceCode, [standard.rule]⟩

def mismatches (policy : Policy) (report : Report) (file : File) : Except Error (List Nat) := do
  let standard ← policy.approved file
  return standard.mismatches (← report.bind file)

end Source
end CWE.Conventions.CommentStyle
