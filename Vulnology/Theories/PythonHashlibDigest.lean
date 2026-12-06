import Vulnology.Theories.Material
import Vulnology.Theories.PythonFunctionReceipt

namespace PythonSource.HashlibDigest

open PythonSource.FunctionReceipt

inductive Algorithm where | sha256 | sha384
  deriving DecidableEq, Lean.FromJson

def Algorithm.spelling : Algorithm → String | .sha256 => "sha256" | .sha384 => "sha384"

/-- Published SHA-2 test values for "abc" and the empty message. These bind
the observed algorithm and selected output width independently of the review. -/
def Algorithm.vectors : Algorithm → String × String
  | .sha256 => ("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  | .sha384 => ("cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7",
      "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b")

structure Trial where
  message : String
  returned : String
  deriving DecidableEq, Lean.FromJson

structure Report extends Header where
  provider : String
  algorithm : Algorithm
  prefixChars : Option Nat
  trials : List Trial
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | wrongProvider | differentBody | invalidWidth | wrongReturn
  deriving DecidableEq

/-- Observe the complete admitted hashlib call and the two published test vectors.
Return the width of the scheme actually executed, in hexadecimal digits. -/
def Report.observe (r : Report) (source sr rr : String) (approval : Approval) : Except Error Nat := do
  (r.toHeader.check "witness-python-label-digest/1" source sr rr approval).mapError Error.header
  let [provider, label] := r.parameters | throw .differentBody
  if r.provider != "python.hashlib" then throw .wrongProvider
  let (abc, empty) := r.algorithm.vectors
  let (suffix, width) := match r.prefixChars with
    | none => ("", abc.length)
    | some n => ("[:" ++ toString n ++ "]", n)
  if width == 0 || width > abc.length then throw .invalidWidth
  let body := "return" ++ provider ++ "." ++ r.algorithm.spelling ++ "(" ++ label ++ ").hexdigest()" ++ suffix
  if !PythonSource.codeToEnd source r.bodySite body then throw .differentBody
  let sample : Trial := ⟨"abc", abc.take width⟩
  if r.trials != [sample, ⟨"", empty.take width⟩, sample] then throw .wrongReturn
  return width

end PythonSource.HashlibDigest
