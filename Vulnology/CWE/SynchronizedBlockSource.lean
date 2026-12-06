import Vulnology.Theories.Material
import Vulnology.CWE.EmptySynchronizedBlock
import Vulnology.CWE.JavaObjectMethod
import Vulnology.Theories.SourceInspectionRule

namespace CWE.MonitorBlock.Source

structure Statement where
  span : SourceByteSpan
  empty : Bool
  deriving Lean.FromJson

structure Region where
  site : Nat
  monitor : SourceByteSpan
  body : SourceByteSpan
  statements : List Statement
  deriving Lean.FromJson

structure Report extends JavaObjectMethod.Header where
  blocks : List Region
  deriving Lean.FromJson

structure Review extends JavaObjectMethod.Approval where
  sites : Option (List Nat)
  deriving Lean.FromJson

inductive Error where
  | header (reason : JavaObjectMethod.Error) | missingSites | differentSites | oversized
  | invalidMonitor | invalidBody | invalidStatement | incompleteStatements
  deriving DecidableEq

private inductive Mode where | normal | line | comment

/-- Javac supplies the syntax trees. Only complete Java trivia may occur in
unreported gaps. A Unicode escape in trivia requires separate lexical evidence. -/
private def layout (semicolons : Bool) : Mode → List Char → Bool
  | .normal, [] => true
  | _, [] => false
  | .normal, '/' :: '/' :: rest => layout semicolons .line rest
  | .normal, '/' :: '*' :: rest => layout semicolons .comment rest
  | .normal, c :: rest => ([' ', '\t', '\n', '\r', Char.ofNat 12].contains c || (semicolons && c == ';')) && layout semicolons .normal rest
  | .line, '\n' :: rest | .line, '\r' :: rest => layout semicolons .normal rest
  | .comment, '*' :: '/' :: rest => layout semicolons .normal rest
  | _, '\\' :: 'u' :: _ => false
  | .line, _ :: rest => layout semicolons .line rest
  | .comment, _ :: rest => layout semicolons .comment rest

private def gap (source : String) (a b : Nat) : Bool :=
  ((SourceByteSpan.mk a b).read source).any fun s => layout false .normal s.toList

private def checked (r : Report) (source : String) (prior : Nat) (b : Region) : Except Error (MonitorBlock JavaObjectMethod.Signature Nat) := do
  (r.toHeader.token source prior b.site "synchronized").mapError Error.header
  let m := b.monitor
  if m.start_byte + 2 ≥ m.end_byte || !gap source (b.site + 12) m.start_byte ||
      (SourceByteSpan.mk m.start_byte (m.start_byte + 1)).read source != some "(" ||
      (SourceByteSpan.mk (m.end_byte - 1) m.end_byte).read source != some ")" ||
      gap source (m.start_byte + 1) (m.end_byte - 1) then throw .invalidMonitor
  if !r.body.containsSpan b.body || !b.body.bracedBody source || !gap source m.end_byte (b.body.start_byte - 1) then throw .invalidBody
  if b.statements.length > 512 then throw .oversized
  let mut cursor := b.body.start_byte
  let mut previousStart : Option Nat := none
  for st in b.statements do
    let s := st.span
    if !b.body.containsSpan s || s.start_byte ≥ s.end_byte then throw .invalidStatement
    let text ← CheckedInput.require .invalidStatement (s.read source)
    if st.empty != (text == ";") || (!st.empty && layout true .normal text.toList) then throw .invalidStatement
    if s.start_byte < cursor then
      -- Javac represents a comma declaration by cumulative variable-tree ranges.
      if previousStart != some s.start_byte || st.empty || s.end_byte ≤ cursor then throw .invalidStatement
    else if !gap source cursor s.start_byte then throw .incompleteStatements
    previousStart := some s.start_byte
    cursor := s.end_byte
  if !gap source cursor b.body.end_byte then throw .incompleteStatements
  return ⟨⟨r.method.toSignature,b.site,some (b.statements.map fun st => !st.empty)⟩,m.start_byte⟩

structure Evidence where
  owner : JavaObjectMethod.Signature
  blocks : List (MonitorBlock JavaObjectMethod.Signature Nat)

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect r source sr rr p := do
    (r.toHeader.check "witness-java-synchronized-blocks/1" source sr rr (some p.toApproval)).mapError Error.header
    let sites ← CheckedInput.require .missingSites p.sites
    if r.blocks.length > 128 then throw .oversized
    if r.blocks.map (·.site) != sites then throw .differentSites
    let mut prior := r.methodSite
    let mut blocks := []
    for b in r.blocks do
      blocks := (← checked r source prior b) :: blocks
      prior := b.site
    return ⟨r.method.toSignature,blocks.reverse⟩
  meaning e := EmptySynchronizedBlock e.owner e.blocks
  decideMeaning _ := inferInstance

end CWE.MonitorBlock.Source
