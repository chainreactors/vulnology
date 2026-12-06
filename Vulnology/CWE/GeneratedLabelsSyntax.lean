import Vulnology.CWE.GeneratedLabels
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.GeneratedLabels

/-- Names recovered from the complete TypeScript declaration. The removed
property can be bound under a different local name. -/
structure Signature where
  entry : String
  parameter : String
  extracted : String
  bound : String
  rest : String
  kept : String

namespace Signature

private def wordChar (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def flush (word : List Char) (tokens : List String) :=
  if word.isEmpty then tokens else String.mk word.reverse :: tokens

/-- Scan the admitted ASCII grammar. Quoted spellings and contiguous ellipses
are atomic. A line break after return changes the JavaScript operation. -/
private def scan : List Char → List Char → List String → Bool → Option (List String)
  | [], word, tokens, quoted => if quoted then none else some (flush word tokens).reverse
  | c :: cs, word, tokens, true =>
    if c == '"' then scan cs [] (String.mk ((c :: word).reverse) :: tokens) false
    else if c == '\\' || c == '\n' || c == '\r' then none else scan cs (c :: word) tokens true
  | '.' :: '.' :: '.' :: cs, word, tokens, false => scan cs [] ("..." :: flush word tokens) false
  | c :: cs, word, tokens, false =>
    if wordChar c then scan cs (c :: word) tokens false
    else
      let complete := flush word tokens
      if c == '"' then scan cs [c] complete true
      else if c.isWhitespace then
        if (c == '\n' || c == '\r') && complete.head? == some "return" then none
        else scan cs [] complete false
      else scan cs [] (String.singleton c :: complete) false

private def readTokens (text : String) := scan text.toList [] [] false

private def fieldBindings (tokens : List String) : Option (String × String × List String) := do
  let first :: ":" :: "string" :: sep :: second :: ":" :: "string" :: rest := tokens | none
  if ![";", ","].contains sep || first == second then none else
    let tail := if rest.head?.any ([";", ","].contains ·) then rest.drop 1 else rest
    return (first, second, tail)

private def valid (n : Signature) : Bool :=
  let locals := [n.entry, n.parameter, n.bound, n.rest]
  locals.Nodup && locals.all (fun s => !["Object", "require", "exports", "tslib_1", "__esModule", "__proto__"].contains s) &&
    (locals ++ [n.extracted, n.kept]).all (fun s => SourceByteSpan.identifier s 0 s)

def read (source : String) : Option Signature := do
  let "export" :: "function" :: entry :: "(" :: param :: ":" :: "{" :: head ← readTokens source | none
  let (first, second, tail) ← fieldBindings head
  let "}" :: ")" :: "{" :: "const" :: "{" :: key :: bindings := tail | none
  let (localKey, restTokens) := match bindings with
    | ":" :: aliasName :: remaining => (aliasName, remaining)
    | other => (key, other)
  let [",", "...", rest, "}", "=", input, ";", "return", receiver, ".", kept, ";", "}"] := restTokens | none
  let sig : Signature := ⟨entry, param, key, localKey, rest, kept⟩
  if input != param || receiver != rest || !sig.valid ||
      !((key == first && kept == second) || (key == second && kept == first)) then none else some sig

private def literal (word : String) := "\"" ++ word ++ "\""

private def emittedTokens (n : Signature) (emit : Emit) : List String :=
  let prelude := [literal "use strict", ";", "Object", ".", "defineProperty", "(", "exports", ",",
    literal "__esModule", ",", "{", "value", ":", "true", "}", ")", ";",
    "exports", ".", n.entry, "=", n.entry, ";"]
  let binding := if n.extracted == n.bound then [n.extracted] else [n.extracted, ":", n.bound]
  let entry := ["function", n.entry, "(", n.parameter, ")", "{", "const", "{"] ++ binding
  let body := match emit with
    | .helper => ["const", "tslib_1", "=", "require", "(", literal "tslib", ")", ";"] ++ entry ++
        ["}", "=", n.parameter, ",", n.rest, "=", "tslib_1", ".", "__rest", "(", n.parameter, ",",
          "[", literal n.extracted, "]", ")"]
    | .nativeRest => entry ++ [",", "...", n.rest, "}", "=", n.parameter]
  prelude ++ body ++ [";", "return", n.rest, ".", n.kept, ";", "}"]

def readEmit (n : Signature) (text : String) : Option Emit := do
  let actual ← readTokens text
  [.helper, .nativeRest].find? (fun emit => actual == emittedTokens n emit)

end Signature
end CWE.GeneratedLabels
