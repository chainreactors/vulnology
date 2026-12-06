import Vulnology.Theories.Material
import Vulnology.CWE.AndroidIntent
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

/-! Source-to-bytecode attribution for the closed gallery receiver. Only the
pure helper runs on a JVM. The Android callback and intent builder are examined
as compiled code; runtime delivery and transmission require another receipt. -/
namespace CWE.Android.Gallery
open CWE.Android

structure Code where
  constructor : List String
  guard : List String
  receiver : List String
  prepare : List String
  deriving Lean.FromJson

structure Input where
  sender : Int
  own : Int
  action : Option String
  deriving Lean.FromJson, BEq

structure Trial extends Input where
  allowed : Bool
  deriving Lean.FromJson

structure Toolchain where
  frameworkRevision : String
  javacRevision : String
  javapRevision : String
  classRevision : String
  javaRevision : String
  deriving Lean.FromJson

structure Report extends Toolchain where
  format : String
  source_sha256 : String
  owner : String
  code : Code
  trials : List Trial
  deriving Lean.FromJson

structure Authority where
  sender : Int
  own : Int
  authorized : Bool
  deriving Lean.FromJson

structure Review extends Toolchain where
  sourceRevision : String
  reportRevision : String
  scope : String
  selected : Option Input
  authority : Option Authority
  contextPackage : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongCompiler | wrongFramework | wrongClass | unsupportedSource
  | wrongGuard | wrongCallback | wrongBuilder | invalidTrials | unknownTrial | ambiguousTrial
  | unknownAuthority | differentAuthority | unknownContext | runtimeUnobserved
  deriving DecidableEq, Repr

def owner := "org.example.gallery.ChangeReceiver"
def action := "org.example.gallery.CHANGED"

def guardCode := [
  "0:iload_1", "1:iflt 22", "4:iload_0", "5:iload_1", "6:if_icmpne 22", "9:ldc String " ++ action,
  "11:aload_2", "12:invokevirtual Method java/lang/String.equals:(Ljava/lang/Object;)Z", "15:ifeq 22",
  "18:iconst_1", "19:goto 23", "22:iconst_0", "23:ireturn"]

def onReceiveCode := [
  "0:aload_0", "1:getstatic Field android/os/Build$VERSION.SDK_INT:I", "4:bipush 34", "6:if_icmplt 34",
  "9:aload_2", "10:ifnull 34", "13:aload_0", "14:invokevirtual Method getSentFromUid:()I",
  "17:invokestatic Method android/os/Process.myUid:()I", "20:aload_2",
  "21:invokevirtual Method android/content/Intent.getAction:()Ljava/lang/String;",
  "24:invokestatic Method accepts:(IILjava/lang/String;)Z", "27:ifeq 34", "30:iconst_1", "31:goto 35",
  "34:iconst_0", "35:putfield Field accepted:Z", "38:return"]

def prepareCode := [
  "0:new class android/content/Intent", "3:dup", "4:aload_0", "5:ldc class org/example/gallery/ChangeReceiver",
  "7:invokespecial Method android/content/Intent.\"<init>\":(Landroid/content/Context;Ljava/lang/Class;)V",
  "10:ldc String " ++ action, "12:invokevirtual Method android/content/Intent.setAction:(Ljava/lang/String;)Landroid/content/Intent;",
  "15:ldc String label", "17:aload_1",
  "18:invokevirtual Method android/content/Intent.putExtra:(Ljava/lang/String;Ljava/lang/String;)Landroid/content/Intent;",
  "21:areturn"]

def matchesHash (x y : String) := SourceDigest.isSha256 x && x == y

def header (r : Report) (source sr rr : String) (a : Review) : Except Error Unit := do
  if !matchesHash sr r.source_sha256 || sr != a.sourceRevision then throw .wrongSource
  if !matchesHash rr a.reportRevision then throw .wrongReport
  if !matchesHash r.frameworkRevision a.frameworkRevision then throw .wrongFramework
  if !matchesHash r.javacRevision a.javacRevision || !matchesHash r.javapRevision a.javapRevision ||
     !matchesHash r.javaRevision a.javaRevision then throw .wrongCompiler
  if !matchesHash r.classRevision a.classRevision then throw .wrongClass
  if r.format != "witness-android-intent/1" || r.owner != owner || source.isEmpty || source.utf8ByteSize > 32768 then
    throw .unsupportedSource

def allows (i : Input) := decide (0 ≤ i.own) && i.sender == i.own && i.action == some action

structure Guard where
  authorized : Bool
  decision : Bool

def Guard.meaning (e : Guard) := ImproperIntentVerificationByBroadcastReceiver
  (observedReceiver true e.authorized false (some e.decision)) () ()

theorem Guard.meaning_iff (e : Guard) : e.meaning ↔ e.decision = true ∧ e.authorized = false := by
  rw [Guard.meaning, receiver_decision]; simp

def receiver : SourceInspection.Rule Report Review Error Guard where
  inspect r source sr rr a := do
    header r source sr rr a
    if a.scope != "guard" then throw .runtimeUnobserved
    if r.code.guard != guardCode then throw .wrongGuard
    if r.code.receiver != onReceiveCode then throw .wrongCallback
    if r.trials.length != 36 || !r.trials.all (fun t => t.allowed == allows t.toInput) then throw .invalidTrials
    let i ← CheckedInput.require .unknownTrial a.selected
    let t ← CheckedInput.lookupUnique .unknownTrial .ambiguousTrial i (r.trials.map fun t => (t.toInput,t))
    let policy ← CheckedInput.require .unknownAuthority a.authority
    if policy.sender != i.sender || policy.own != i.own then throw .differentAuthority
    return ⟨policy.authorized,t.allowed⟩
  meaning := Guard.meaning
  decideMeaning e := decidable_of_iff _ e.meaning_iff.symm

structure Prepared where
  contextPackage : String

/-- Observe only this method. The most conservative classification marks every
payload as sensitive; there is still no sending call in the bytecode. -/
def Prepared.model (e : Prepared) : Transmission Unit String String String where
  sent _ := False
  forOtherApps _ := True
  address _ := .component e.contextPackage owner
  carries _ data := data = "label"
  sensitive _ := True

def builder : SourceInspection.Rule Report Review Error Prepared where
  inspect r source sr rr a := do
    header r source sr rr a
    if a.scope != "builder" then throw .runtimeUnobserved
    if r.code.prepare != prepareCode then throw .wrongBuilder
    let pkg ← CheckedInput.require .unknownContext a.contextPackage
    if pkg.isEmpty then throw .unknownContext
    return ⟨pkg⟩
  meaning e := ImplicitIntentForSensitiveCommunication e.model ()
  decideMeaning e := .isFalse (explicit_target (app := e.contextPackage) (name := owner) rfl)

end CWE.Android.Gallery
