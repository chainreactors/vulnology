import Vulnology.Theories.SourceTextFields

namespace SourceXML

/-- Restricted data-only XML: no entities, text nodes, namespaces or attribute expansion.
A caller can require the byte offset of an opening tag in the original document. -/
structure Tag where
  name : String
  attrs : List (String × String) := []
  site : Option Nat := none
  deriving BEq

private def space (c : Char) := [' ', '\n', '\r', '\t'].contains c
private def word (c : Char) := c.isAlphanum || c == '-' || c == '_'

private def quoted (cs : List Char) : Option (List Char × List Char) := do
  let quote :: rest := cs | none
  if quote != '"' && quote != '\'' then none else
    let (value, stop) := rest.span (· != quote)
    let _ :: remaining := stop | none
    return (value, remaining)

private def attributes : Nat → List Char → Option (List (String × String) × Bool)
  | 0, _ => none
  | fuel+1, cs => do
    let rest := cs.dropWhile space
    if rest.isEmpty then return ([],false)
    if rest == ['/'] then return ([],true)
    if !cs.head?.any space then none else
      let (name,tail) := rest.span word
      if name.isEmpty then none else
        let '=' :: afterEq := tail.dropWhile space | none
        let (value,remaining) ← quoted (afterEq.dropWhile space)
        if value.contains '&' then none else
          let (others,empty) ← attributes fuel remaining
          let key := String.mk name
          if others.any (fun a => a.1 == key) then none else
            return ((key,String.mk value)::others,empty)

private def element (site : Nat) (body : List Char) : Option (List Tag) := do
  match body with
  | '/' :: rest =>
    let (name,tail) := rest.span word
    if name.isEmpty || !tail.all space then none else return [⟨"/" ++ String.mk name,[],none⟩]
  | cs =>
    let (name,tail) := cs.span word
    if name.isEmpty then none else
      let (attrs,empty) ← attributes 16 tail
      let name := String.mk name
      let opening := Tag.mk name attrs (some site)
      return if empty then [opening,⟨"/" ++ name,[],none⟩] else [opening]

structure PublicDoctype where
  root : String
  publicId : String
  systemId : String

private def afterSpace (cs : List Char) : Option (List Char) :=
  if cs.head?.any space then some (cs.dropWhile space) else none

private def matchesDoctype (declaration : List Char) (expected : PublicDoctype) : Bool := Id.run do
  let (keyword, suffix) := declaration.span (fun c => !space c)
  if keyword != "!DOCTYPE".toList then return false
  let some rest := afterSpace suffix | return false
  let (root, suffix) := rest.span word
  if String.mk root != expected.root then return false
  let some rest := afterSpace suffix | return false
  let (kind, suffix) := rest.span word
  if kind != "PUBLIC".toList then return false
  let some rest := afterSpace suffix | return false
  let some (pub, suffix) := quoted rest | return false
  let some rest := afterSpace suffix | return false
  let some (system, suffix) := quoted rest | return false
  let words := (SourceTextFields.split space pub).filter (!·.isEmpty)
  return !pub.contains '\t' && String.mk (List.intercalate [' '] words) == expected.publicId &&
    String.mk system == expected.systemId && suffix.all space

def matchesContent (source : String) (doctype : Option PublicDoctype) (expected : List (Tag × String)) : Bool := Id.run do
  let parts := SourceTextFields.split (· == '<') source.toList
  let first :: rest := parts | return false
  if !first.all space then return false
  let mut offset := (String.mk first).utf8ByteSize
  let mut elements := rest
  if let some dtd := doctype then
    let declaration :: more := rest | return false
    let [body, tail] := SourceTextFields.split (· == '>') declaration | return false
    if !matchesDoctype body dtd || !tail.all space then return false
    elements := more
    offset := offset + 1 + (String.mk declaration).utf8ByteSize
  let mut remaining := expected
  for part in elements do
    let [body,tail] := SourceTextFields.split (· == '>') part | return false
    let some tags := element offset body | return false
    let mut after := ""
    for parsed in tags do
      if !after.isEmpty then return false
      let (wanted, text) :: more := remaining | return false
      after := text
      if parsed.name != wanted.name || parsed.attrs.length != wanted.attrs.length ||
          !parsed.attrs.all wanted.attrs.contains || !(wanted.site.all (fun n => parsed.site == some n)) then return false
      remaining := more
    if after.isEmpty then
      if !tail.all space then return false
    else
      let text := ((tail.dropWhile space).reverse.dropWhile space).reverse
      if text != after.toList || text.contains '&' then return false
    offset := offset + 1 + (String.mk part).utf8ByteSize
  return remaining.isEmpty

def matchesTags (source : String) (doctype : Option PublicDoctype) (expected : List Tag) : Bool :=
  matchesContent source doctype (expected.map fun tag => (tag, ""))

abbrev Content := List (SourceXML.Tag × String)

def wrap (name : String) (body : Content) (text := "") : Content :=
  (⟨name,[],none⟩,text) :: body ++ [(⟨"/" ++ name,[],none⟩,"")]

def leaf (name value : String) := wrap name [] value

end SourceXML
