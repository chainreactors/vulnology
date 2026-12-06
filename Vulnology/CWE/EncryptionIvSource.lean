import Vulnology.Theories.Material
import Vulnology.CWE.EncryptionIvStream
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.EncryptionIV.Go

structure Bindings where
  suite : String
  limit : Option Nat
  deriving Lean.FromJson

structure Observation where
  calls : Nat
  seals : Nat
  refused : Nat
  wireBytes : Nat
  slots : List Nat
  deriving DecidableEq, Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  go_sha256 : String
  go : String
  entry : String
  bindings : Bindings
  observed : Observation
  deriving Lean.FromJson

structure Policy where
  scope : SourcePolicy.Scope
  reportRevision : String
  studyRevision : Option String
  keyCoverage : Option String
  deriving Lean.FromJson

structure Study where
  suite : String
  reference : String
  «section» : String
  requirement : String
  generator : String
  goVersion : String
  generatorBasis : Option String
  systemScope : Option String
  adequateUnpredictability : Option Bool
  deriving Lean.FromJson

inductive Rule where | nonce | iv deriving DecidableEq
inductive Failure where
  | wrongSource | wrongReport | wrongCompiler | wrongScope | unreviewedStudy | wrongStudy | differentSuite
  | wrongBody | invalidLimit | incompleteReplay | incompleteKeyScope | wrongRequirement | wrongGenerator
  | unknownPredictionQuality | nonNonceMethod
  deriving DecidableEq

private def named (s : String) := !s.toList.all Char.isWhitespace

private def counterBody (entry : String) (limit : Nat) : String :=
  "package envelope\n" ++
  "\n" ++
  "import (\n" ++
  "\t\"crypto/aes\"\n" ++
  "\t\"crypto/cipher\"\n" ++
  "\t\"crypto/rand\"\n" ++
  "\t\"sync\"\n" ++
  ")\n" ++
  "\n" ++
  "func " ++ entry ++ "() (func([16]byte) ([]byte, bool), error) {\n" ++
  "\tvar key [32]byte\n" ++
  "\tif _, err := rand.Read(key[:]); err != nil {\n" ++
  "\t\treturn nil, err\n" ++
  "\t}\n" ++
  "\tblock, err := aes.NewCipher(key[:])\n" ++
  "\tif err != nil {\n" ++
  "\t\treturn nil, err\n" ++
  "\t}\n" ++
  "\tbox, err := cipher.NewGCM(block)\n" ++
  "\tif err != nil {\n" ++
  "\t\treturn nil, err\n" ++
  "\t}\n" ++
  "\tvar lock sync.Mutex\n" ++
  "\tvar next uint16\n" ++
  "\treturn func(label [16]byte) ([]byte, bool) {\n" ++
  "\t\tlock.Lock()\n" ++
  "\t\tdefer lock.Unlock()\n" ++
  "\t\tif next == " ++ toString limit ++ " {\n" ++
  "\t\t\treturn nil, false\n" ++
  "\t\t}\n" ++
  "\t\tvar nonce [12]byte\n" ++
  "\t\tnonce[11] = byte(next)\n" ++
  "\t\tnext++\n" ++
  "\t\tsealed := box.Seal(nil, nonce[:], label[:], nil)\n" ++
  "\t\treturn append(nonce[:], sealed...), true\n" ++
  "\t}, nil\n" ++
  "}\n"

private def randomBody (entry : String) : String :=
  "package envelope\n" ++
  "\n" ++
  "import (\n" ++
  "\t\"crypto/aes\"\n" ++
  "\t\"crypto/cipher\"\n" ++
  "\t\"crypto/rand\"\n" ++
  ")\n" ++
  "\n" ++
  "func " ++ entry ++ "() (func([16]byte) ([]byte, bool), error) {\n" ++
  "\tvar key [32]byte\n" ++
  "\tif _, err := rand.Read(key[:]); err != nil {\n" ++
  "\t\treturn nil, err\n" ++
  "\t}\n" ++
  "\tblock, err := aes.NewCipher(key[:])\n" ++
  "\tif err != nil {\n" ++
  "\t\treturn nil, err\n" ++
  "\t}\n" ++
  "\treturn func(label [16]byte) ([]byte, bool) {\n" ++
  "\t\tvar iv [aes.BlockSize]byte\n" ++
  "\t\tif _, err := rand.Read(iv[:]); err != nil {\n" ++
  "\t\t\treturn nil, false\n" ++
  "\t\t}\n" ++
  "\t\tvar sealed [aes.BlockSize]byte\n" ++
  "\t\tcipher.NewCBCEncrypter(block, iv[:]).CryptBlocks(sealed[:], label[:])\n" ++
  "\t\treturn append(iv[:], sealed[:]...), true\n" ++
  "\t}, nil\n" ++
  "}\n"

inductive Evidence where
  | counter (rule : Rule) (limit : Nat) (fits : limit ≤ 256)
  | random (enough : Bool)

def Evidence.stream : Evidence → Stream
  | .counter _ n h => .counter n h
  | .random enough => .random enough

def Evidence.expectedWeak (e : Evidence) (d : Draws) (c : Nat) : Prop :=
  match e with | .counter .. => False | .random enough => (d c).isSome = true ∧ enough = false

def Evidence.certified (e : Evidence) : Prop :=
  (∀ d c, GenerationOfWeakInitializationVector (e.stream.model d) (e.stream.requirements d) c ↔ e.expectedWeak d c) ∧
  match e with
  | .counter _ n h => ∀ d a b, ¬ ReusingNonceKeyPair ((Stream.counter n h).model d) a b
  | .random _ => True

def Evidence.active (e : Evidence) (c : Nat) (drawn : Bool) : Bool :=
  match e with | .counter _ n _ => c < n | .random _ => drawn

theorem Evidence.certificate (e : Evidence) : e.certified := by
  cases e with
  | counter r n h => exact ⟨fun d c => ⟨counter_no_weak_iv n h d c,False.elim⟩,counter_no_reuse n h⟩
  | random enough => exact ⟨random_weak_iff enough,trivial⟩

theorem Evidence.active_iff (e : Evidence) (c : Nat) (d : Draws) :
    e.active c (d c).isSome = true ↔ (e.stream.vector d c).isSome = true := by
  cases e with
  | counter _ n h =>
    simp only [active,stream,Stream.vector,emission n h]
    by_cases hc : c < n <;> simp [hc]
  | random enough => cases h : d c <;> simp [active,stream,Stream.vector,h]

def inspect (rule : Rule) (src sr rr studyRev : String) (r : Report) (p : Policy) (s : Study) : Except Failure Evidence := do
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || p.scope.revision != sr then throw .wrongSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr || r.format != "witness-go-encryption-iv/1" then throw .wrongReport
  if !named r.go || !SourceDigest.isSha256 r.go_sha256 then throw .wrongCompiler
  if p.scope.language != "go" || p.scope.callable != r.entry || !SourceByteSpan.identifier r.entry 0 r.entry then throw .wrongScope
  if !SourceDigest.isSha256 studyRev || p.studyRevision != some studyRev then throw .unreviewedStudy
  if s.goVersion != r.go then throw .wrongStudy
  if r.bindings.suite != s.suite then throw .differentSuite
  if s.suite == "aes-gcm-counter" then
    let n ← CheckedInput.require .invalidLimit r.bindings.limit
    if n == 0 then throw .invalidLimit
    if bound : n ≤ 256 then
      if src != counterBody r.entry n then throw .wrongBody
      if r.observed != ⟨n+2,n,2,44,List.range n⟩ then throw .incompleteReplay
      if p.keyCoverage != some "one exclusive key for the complete lifetime of this sealer" then throw .incompleteKeyScope
      if s.reference != "NIST SP 800-38D" || s.section != "8.2.1" || s.requirement != "per-key uniqueness" then throw .wrongRequirement
      if s.generator != "serialized 96-bit deterministic invocation field" then throw .wrongGenerator
      return .counter rule n bound
    else throw .invalidLimit
  if s.suite != "aes-cbc-random" then throw .differentSuite
  if r.bindings.limit.isSome || src != randomBody r.entry then throw .wrongBody
  if r.observed != ⟨3,3,0,32,[]⟩ then throw .incompleteReplay
  if rule == .nonce then throw .nonNonceMethod
  if s.reference != "NIST SP 800-38A" || s.section != "6.2 and Appendix C" || s.requirement != "unpredictability before plaintext selection" then
    throw .wrongRequirement
  if s.generator != "crypto/rand.Read fills the entire 128-bit IV before encryption" then throw .wrongGenerator
  let basis ← CheckedInput.require .unknownPredictionQuality s.generatorBasis
  let scope ← CheckedInput.require .unknownPredictionQuality s.systemScope
  if !named basis || !named scope then throw .unknownPredictionQuality
  return .random (← CheckedInput.require .unknownPredictionQuality s.adequateUnpredictability)

def Evidence.weakIfGenerated : Evidence → Bool
  | .counter .. => false
  | .random enough => !enough

theorem Evidence.weak_iff (e : Evidence) (d : Draws) (c : Nat) :
    GenerationOfWeakInitializationVector (e.stream.model d) (e.stream.requirements d) c ↔
    (e.stream.vector d c).isSome = true ∧ e.weakIfGenerated = true := by
  rw [(e.certificate.1 d c)]
  cases e with
  | counter _ _ _ => simp [expectedWeak,weakIfGenerated]
  | random enough => cases enough <;> cases h : d c <;> simp [expectedWeak,weakIfGenerated,stream,Stream.vector,h]

theorem verified {result : Except Failure Evidence} (c : Nat) (drawn seen weak : Bool)
    (obligation : result.map (fun e => (e.active c drawn,e.weakIfGenerated)) = .ok (seen,weak)) :
    ∃ e, result = .ok e ∧ e.certified ∧ e.active c drawn = seen ∧ e.weakIfGenerated = weak ∧
      ∀ d i, GenerationOfWeakInitializationVector (e.stream.model d) (e.stream.requirements d) i ↔
        weak = true ∧ e.active i (d i).isSome = true := by
  cases result with
  | error _ => contradiction
  | ok e =>
    have pair := Except.ok.inj obligation
    obtain ⟨active,flag⟩ := Prod.mk.inj pair
    refine ⟨e,rfl,e.certificate,active,flag,?_⟩
    intro d i
    rw [e.weak_iff,← flag,e.active_iff]
    exact and_comm

end CWE.EncryptionIV.Go
