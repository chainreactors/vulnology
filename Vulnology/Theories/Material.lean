import Lean

/- Material interpretation is a Lean library, not a second evidence runtime.
   JSON text parsing happens during elaboration. Domain decoding and subsequent
   claims remain ordinary Lean terms and proofs. -/
namespace CWE

namespace Material
open Lean Elab Term

private def quoteList (type : Expr) (values : List Expr) : Expr :=
  values.foldr (fun value tail =>
    mkApp3 (mkConst ``List.cons [.zero]) type value tail)
    (mkApp (mkConst ``List.nil [.zero]) type)

private partial def quoteJson : Json → Expr
  | .null => mkConst ``Json.null
  | .bool b => mkApp (mkConst ``Json.bool) (toExpr b)
  | .num n => mkApp (mkConst ``Json.num)
      (mkApp2 (mkConst ``JsonNumber.mk) (toExpr n.mantissa) (toExpr n.exponent))
  | .str s => mkApp (mkConst ``Json.str) (toExpr s)
  | .arr values => mkApp (mkConst ``Json.arr)
      (mkApp2 (mkConst ``List.toArray [.zero]) (mkConst ``Json)
        (quoteList (mkConst ``Json) (values.toList.map quoteJson)))
  | .obj fields =>
      let pairType := mkApp2 (mkConst ``Prod [.zero, .zero])
        (mkConst ``String) (mkConst ``Json)
      let pairs := fields.fold (init := []) fun pairs key value =>
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero])
          (mkConst ``String) (mkConst ``Json) (toExpr key) (quoteJson value)) :: pairs
      mkApp (mkConst ``Json.mkObj) (quoteList pairType pairs.reverse)

section
open Std.Internal.Parsec Std.Internal.Parsec.String

private def codeUnit : Parser Nat := do
  let mut n := 0
  for _ in [:4] do n := 16 * n + (← Json.Parser.hexChar)
  return n

private def surrogateTail (high : Nat) : Parser Char := do
  if high >= 0xdc00 then fail "isolated low surrogate in JSON string"
  skipString "\\u" <|> fail "expected low surrogate after high surrogate"
  let low ← codeUnit
  if low < 0xdc00 || low >= 0xe000 then fail "expected low surrogate after high surrogate"
  return Char.ofNat (0x10000 + (high - 0xd800) * 0x400 + (low - 0xdc00))

/-- Lean 4.19 converts each surrogate code unit to NUL before quoting. Join actual
pairs in JSON strings and copy all other spans verbatim to the standard parser. -/
private partial def normalizePairs (it start : String.Iterator) (out : String) (quoted : Bool) :
    Except (String.Iterator × String) String :=
  if !it.hasNext then .ok (out ++ start.extract it)
  else
    let c := it.curr
    let next := it.next
    if quoted && c == '\\' && next.hasNext then
      if next.curr != 'u' then normalizePairs next.next start out true
      else
        match codeUnit next.next with
        | .error pos err => .error (pos, err)
        | .success stop unit =>
          if unit < 0xd800 || unit >= 0xe000 then normalizePairs stop start out true
          else
            match surrogateTail unit stop with
            | .error pos err => .error (pos, err)
            | .success after scalar => normalizePairs after after ((out ++ start.extract it).push scalar) true
    else normalizePairs next start out (if c == '"' then !quoted else quoted)

private def parseMaterial (text : String) : Except String Json := do
  if !text.contains '\\' then return ← Json.parse text
  let normalized ← (normalizePairs text.mkIterator text.mkIterator "" false).mapError fun (pos, err) =>
    s!"offset {pos.i.byteIdx}: {err}"
  Json.parse normalized

end

/-- Parsing generates a JSON term, not a theorem about the source text. -/
elab "material_json% " raw:str : term => do
  match parseMaterial raw.getString with
  | .ok value => return quoteJson value
  | .error error => throwError "invalid material JSON: {error}"

/-- Interpret a closed String using the expected type's FromJson instance.
    No evidence object, decoder registry or custom quotation instance is needed.
    Decoder success is proved using ordinary kernel-checkable computation. -/
elab "material% " input:term:arg : term <= expectedType => do
  let input ← elabTermEnsuringType input (mkConst ``String)
  let input ← Meta.whnf (← instantiateMVars input)
  let some text := Meta.getStringValue? input
    | throwError "material% expects a String reducible to a literal"
  let raw := Syntax.mkStrLit text
  elabTerm (← `((Lean.fromJson? (material_json% $raw:str)).toOption.get (by decide)))
    expectedType

end Material
end CWE
