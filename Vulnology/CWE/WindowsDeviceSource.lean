import Vulnology.Theories.Material
import Vulnology.CWE.WindowsDeviceName
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.WindowsDeviceName.Source

inductive Target where
  | device | ordinary | invalid
  deriving DecidableEq

private def Target.label : Target → String
  | .device => "device" | .ordinary => "ordinary" | .invalid => "invalid"

/-- A single final component below the fixed drive directory, using the
classic DOS device families. Reserved punctuation has no device target. -/
def classify (leaf : String) : Option Target := Id.run do
  let cs := leaf.toList
  let permitted := fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
    "¹²³ ._?*|\"<>-".toList.contains c
  if cs.isEmpty || cs.length > 40 || !cs.all permitted || cs.all (fun c => c == ' ' || c == '.') then return none
  if cs.any (fun c => "*?\"<>|".toList.contains c) then return some .invalid
  let stem := ((cs.takeWhile (· != '.')).reverse.dropWhile (· == ' ')).reverse
  let upper := String.mk (stem.map Char.toUpper)
  let port := (["COM","LPT"] : List String).any fun p =>
    "123456789¹²³".toList.any (fun digit => upper == p.push digit)
  return some (if port || ["CON","PRN","AUX","NUL"].contains upper then .device else .ordinary)

structure Sites where
  leaf : Nat
  build : Nat
  «omit» : Nat
  skipped : Nat
  check : Nat
  hold : Nat
  regular : Nat
  finish : Nat
  deriving Lean.FromJson

structure Trial where
  useForm : Bool
  mode : String
  reads : List String
  joins : List (List String)
  checks : List (List String)
  queued : List (List String)
  trace : List Nat
  returned : String
  target : String
  reserved : Bool
  deriving Lean.FromJson

structure Report extends PythonSource.FunctionReceipt.Header where
  root : String
  label : String
  configured : String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Policy extends PythonSource.FunctionReceipt.Approval where
  pythonRevision : String
  grammar : String
  root : String
  label : String
  configured : String
  useForm : Bool
  mode : String
  accepted : Option (List (Option String))
  external : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | differentInterpreter | differentCall | unsupportedGrammar
  | invalidProgram | unknownHandling | unknownOrigin | incompleteModes | differentInput | differentJoin | differentTarget
  | differentDispatch | differentReturn
  deriving DecidableEq

private def program (r : Report) (src : String) : Bool := Id.run do
  let s := r.sites
  let code := PythonSource.codeBetween src
  return r.parameters == ["root","read_form","configured","use_form","mode","join","classify","queue"] &&
    r.bodySite == s.leaf && [(s.leaf,"leaf"),(s.build,"path"),(s.omit,"if"),(s.skipped,"return"),
     (s.check,"if"),(s.hold,"queue"),(s.regular,"queue"),(s.finish,"return")].all
      (fun (site,id) => SourceByteSpan.identifier src site id) &&
    code s.leaf s.build "leaf=read_form()ifuse_formelseconfigured" &&
    code s.build s.omit "path=join(root,leaf)" && code s.omit s.skipped "ifmode==\"omit\":" &&
    code s.skipped s.check "returnpath" && code s.check s.hold "ifmode==\"check\"andclassify(path)==\"device\":" &&
    code s.hold s.regular "queue(\"hold\",path)else:" && code s.regular s.finish "queue(\"regular\",path)" &&
    PythonSource.codeToEnd src s.finish "returnpath"

structure Evidence where
  path : String
  target : Target
  fromUser : Bool
  observed : Option String
  accepted : List (Option String)

def Evidence.model (e : Evidence) : WindowsDeviceName Unit String Unit Target String where
  reference := ⟨fun _ => True,fun _ n => n = e.path,
    fun _ n r => n = e.path ∧ e.target ≠ .invalid ∧ r = e.target,
    fun _ _ => False,fun _ _ _ => False⟩
  directory _ _ := ()
  directlySpecifies _ _ _ r := r = .ordinary
  observed _ n act := n = e.path ∧ act = e.observed
  acceptable _ _ _ act := act ∈ e.accepted
  constructedFromUser _ n := e.fromUser = true ∧ n = e.path
  designatesDevice _ n r := n = e.path ∧ r = .device

theorem Evidence.finding_iff (e : Evidence) : ImproperHandlingOfWindowsDeviceNames e.model () ↔
    e.fromUser = true ∧ e.target = .device ∧ e.observed ∉ e.accepted := by
  constructor
  · rintro ⟨_,_,_,⟨user,rfl⟩,⟨_,rfl⟩,_,_,⟨_,_,target⟩,_,⟨_,rfl⟩,wrong⟩
    exact ⟨user,target.symm,wrong⟩
  · rintro ⟨user,device,wrong⟩
    refine ⟨e.path,.device,e.observed,⟨user,rfl⟩,⟨rfl,rfl⟩,trivial,rfl,⟨rfl,?_,device.symm⟩,(show Target.device ≠ Target.ordinary from by decide),⟨rfl,rfl⟩,wrong⟩
    simp [device]

private def observe (r : Report) (t : Trial) : Except Error (String × Target × Option String) := do
  let s := r.sites
  let leaf := if t.useForm then r.label else r.configured
  let path := r.root ++ "\\" ++ leaf
  if t.reads != (if t.useForm then [r.label] else []) then throw .differentInput
  if t.joins != [[r.root,leaf,path]] then throw .differentJoin
  let kind ← CheckedInput.require .unsupportedGrammar (classify leaf)
  let last := leaf.toList.getLast?
  let reserved := kind != .ordinary || last == some ' ' || last == some '.'
  if t.target != kind.label || t.reserved != reserved then throw .differentTarget
  let checked := t.mode == "check"
  let omitted := t.mode == "omit"
  let held := checked && kind == .device
  let act := if omitted then none else some (if held then "hold" else "regular")
  let calls := act.toList.map (fun a => [a,path])
  let trace := [s.leaf,s.build,s.omit] ++ (if omitted then [s.skipped] else [s.check,if held then s.hold else s.regular,s.finish])
  if t.trace != trace || t.checks != (if checked then [[path,kind.label]] else []) || t.queued != calls then throw .differentDispatch
  if t.returned != path then throw .differentReturn
  return (path,kind,act)

def inspect (r : Report) (src sr rr : String) (p : Policy) : Except Error Evidence := do
  (r.toHeader.check "witness-python-card-name/1" src sr rr p.toApproval).mapError Error.header
  if r.python_sha256 != p.pythonRevision then throw .differentInterpreter
  if p.grammar != "classic-dos-final-component/1" || p.root != "C:\\Shelf" then throw .unsupportedGrammar
  if (r.root,r.label,r.configured) != (p.root,p.label,p.configured) then throw .differentCall
  if !program r src then throw .invalidProgram
  let modes := [true,false].flatMap fun ext => ["file","check","omit"].map fun mode => (ext,mode)
  if r.trials.map (fun t => (t.useForm,t.mode)) != modes then throw .incompleteModes
  let observed ← r.trials.mapM fun t => do return ((t.useForm,t.mode),← observe r t)
  let (_,path,kind,act) ← CheckedInput.require .incompleteModes (observed.find? fun (pair,_) => pair == (p.useForm,p.mode))
  let external ← CheckedInput.require .unknownOrigin p.external
  let accepted ← CheckedInput.require .unknownHandling p.accepted
  if !accepted.Nodup || !accepted.all (fun a => [none,some "hold",some "regular"].contains a) then throw .unknownHandling
  return ⟨path,kind,external && p.useForm,act,accepted⟩

def rule : SourceInspection.Rule Report Policy Error Evidence where
  inspect := inspect
  meaning e := ImproperHandlingOfWindowsDeviceNames e.model ()
  decideMeaning e := decidable_of_iff _ e.finding_iff.symm

end CWE.WindowsDeviceName.Source
