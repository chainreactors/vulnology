import Vulnology.Theories.Material
import Vulnology.CWE.PageCaption
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest

namespace CWE.WebPageGeneration.CaptionSource

structure Node where
  kind : String
  value : Option String
  deriving Lean.FromJson, DecidableEq

structure Trial where
  input : String
  requested : String
  page : String
  children : List Node
  html : String
  deriving Lean.FromJson

structure Receipt where
  format : String
  source_sha256 : String
  browser : String
  control : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  browser : String
  document : String
  author : Option String
  reader : Option String
  literalRequired : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentBrowser | wrongScope | unsupportedSource
  | unknownAuthor | unknownReader | invalidPrincipal | missingPolicy | unsupportedPolicy
  | incompleteTrials | wrongInput | differentPage | differentNodes | differentSerialization
  deriving DecidableEq

private def document := "https://preview.invalid/card"

private def sourceText (id : String) := String.intercalate "\n" [
  "<!doctype html>", "<meta charset=\"utf-8\">", "<p id=\"" ++ id ++ "\"></p>", "<script>",
  "const value = new URLSearchParams(location.search).get(\"" ++ id ++ "\");",
  "document.getElementById(\"" ++ id ++ "\").textContent = value;", "</script>", ""]

private def principal (who : Option String) (missing : Error) : Except Error String := do
  let name ← CheckedInput.require missing who
  if name.toList.all Char.isWhitespace then throw .invalidPrincipal
  return name

/-- The supported observations are deliberately finite. Compare the decoded
query, selected document, complete node list and observed serialization. -/
private def readTrial (id author reader input query html : String) (t : Trial) : Except Error Caption := do
  let page := document ++ "?" ++ id ++ "=" ++ query
  if t.input != input then throw .wrongInput
  if t.requested != page || t.page != page then throw .differentPage
  if t.children != [⟨"#text", some input⟩] then throw .differentNodes
  if t.html != html then throw .differentSerialization
  return ⟨t.page,t.requested,author,reader,.text⟩

def inspect (r : Receipt) (src sr rr : String) (a : Review) : Except Error (List Caption) := do
  if r.format != "witness-page-caption/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || sr != r.source_sha256 || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if r.browser.isEmpty || r.browser != a.browser then throw .differentBrowser
  let id := r.control
  if a.scope.language != "html" || a.scope.callable != id || a.document != document then throw .wrongScope
  if id.isEmpty || id.length > 24 || !id.toList.all (fun c => 'a' ≤ c && c ≤ 'z') ||
      src != sourceText id then throw .unsupportedSource
  let author ← principal a.author .unknownAuthor
  let reader ← principal a.reader .unknownReader
  let literal ← CheckedInput.require .missingPolicy a.literalRequired
  if !literal then throw .unsupportedPolicy
  let [plain,marked] := r.trials | throw .incompleteTrials
  return [← readTrial id author reader "orchid" "orchid" "orchid" plain,
    ← readTrial id author reader "<leaf> & orchid" "%3Cleaf%3E+%26+orchid" "&lt;leaf&gt; &amp; orchid" marked]

def rule : SourceInspection.Rule Receipt Review Error (List Caption) where
  inspect := inspect
  meaning observed := ∃ c ∈ observed, c.violation
  decideMeaning observed := inferInstanceAs (Decidable (∃ c ∈ observed, c.violation))

end CWE.WebPageGeneration.CaptionSource
