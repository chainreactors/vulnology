import Lean
import Vulnology.Core.Audit
import Vulnology.Runner.Kernel

/-! Native Lake `lintDriver` (`lake lint`).
    Verifies repository-wide Lean soundness (`sorry=0`, `axiom=0`, `unsafe=0`),
    kernel axiom footprints across `Vulnology.Core` & `Vulnology.Adapters`,
    MITRE CWE 5.0 View-1000/1003 inventory completeness, and README local links. -/

open Lean
open Vulnology.Core
open Vulnology.Runner

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Strip Lean comments (`--`, nested `/- ... -/`) and string literals (`"..."`, `r#"..."#`),
    preserving line breaks so line-start declarations remain intact. -/
private def stripCommentsAndStrings (src : String) : String := Id.run do
  let chars := src.toList.toArray
  let n := chars.size
  let mut out : Array Char := #[]
  let mut i := 0
  let mut blockDepth := 0
  while i < n do
    let c := chars[i]!
    if blockDepth > 0 then
      if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if c == '-' && i + 1 < n && chars[i + 1]! == '/' then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else if c == '/' && i + 1 < n && chars[i + 1]! == '-' then
      blockDepth := 1
      i := i + 2
    else if c == '-' && i + 1 < n && chars[i + 1]! == '-' then
      i := i + 2
      while i < n && chars[i]! != '\n' do
        i := i + 1
    else if c == 'r' && i + 1 < n && chars[i + 1]! == '#' &&
        (i == 0 || !isIdentChar chars[i - 1]!) then
      let mut hashes := 0
      let mut j := i + 1
      while j < n && chars[j]! == '#' do
        hashes := hashes + 1
        j := j + 1
      if j < n && chars[j]! == '"' then
        i := j + 1
        out := out.push ' '
        while i < n do
          if chars[i]! == '"' then
            let mut k := 0
            while k < hashes && i + 1 + k < n && chars[i + 1 + k]! == '#' do
              k := k + 1
            if k == hashes then
              i := i + 1 + hashes
              break
          if chars[i]! == '\n' then out := out.push '\n'
          i := i + 1
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      while i < n do
        if chars[i]! == '\\' && i + 1 < n then
          i := i + 2
        else if chars[i]! == '"' then
          i := i + 1
          break
        else
          if chars[i]! == '\n' then out := out.push '\n'
          i := i + 1
    else
      out := out.push c
      i := i + 1
  return String.mk out.toList

private def hasWord (text word : String) : Bool := Id.run do
  let chars := text.toList.toArray
  let target := word.toList.toArray
  let n := chars.size
  let m := target.size
  if m == 0 || n < m then return false
  for i in [:n - m + 1] do
    let prevOk := i == 0 || !isIdentChar chars[i - 1]!
    let nextOk := i + m == n || !isIdentChar chars[i + m]!
    if prevOk && nextOk then
      let mut eq := true
      for j in [:m] do
        if chars[i + j]! != target[j]! then
          eq := false
          break
      if eq then return true
  return false

private def hasLineDeclKeyword (text kw : String) : Bool :=
  (text.splitOn "\n").any fun line =>
    let trimmed := line.trimLeft
    let rest :=
      if trimmed.startsWith "private " then (trimmed.drop 8).trimLeft
      else if trimmed.startsWith "protected " then (trimmed.drop 10).trimLeft
      else trimmed
    if rest.startsWith kw then
      let tail := rest.drop kw.length
      tail.isEmpty || !isIdentChar (tail.get 0)
    else
      false

private partial def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.pathExists) then
    return #[]
  let mut acc : Array System.FilePath := #[]
  for entry in (← dir.readDir) do
    let p := entry.path
    if ← p.isDir then
      acc := acc ++ (← collectLeanFiles p)
    else if p.extension == some "lean" then
      acc := acc.push p
  return acc

private def isExpectedSorryFile (rel : String) : Bool :=
  rel.endsWith "VulnologyTests/Corpus/Evidence.lean" ||
  rel.endsWith "VulnologyTests\\Corpus\\Evidence.lean"

private def checkSourceSoundness (baseDir : System.FilePath) : IO (Nat × Array String) := do
  let mut files : Array System.FilePath := #[]
  let rootFile := baseDir / "Vulnology.lean"
  if ← rootFile.pathExists then
    files := files.push rootFile
  for sub in ["Vulnology", "VulnologyExamples", "VulnologyTests"] do
    files := files ++ (← collectLeanFiles (baseDir / sub))

  let mut issues : Array String := #[]
  for path in files do
    let clean := stripCommentsAndStrings (← IO.FS.readFile path)
    let rel := path.toString
    if hasWord clean "sorry" && !isExpectedSorryFile rel then
      issues := issues.push s!"contains sorry: {rel}"
    if hasLineDeclKeyword clean "axiom" then
      issues := issues.push s!"declares axiom: {rel}"
    if hasLineDeclKeyword clean "unsafe" then
      issues := issues.push s!"declares unsafe: {rel}"
  return (files.size, issues)

private def checkAdapterAxioms (oleanDirs : List System.FilePath) : IO (Nat × Array String) := do
  let env ← loadKernelEnv oleanDirs
  let mut checked := 0
  let mut issues : Array String := #[]
  for (name, cinfo) in env.constants.map₁.toList do
    let ns := name.toString
    if ns.startsWith "Vulnology.Adapters." || ns.startsWith "Vulnology.Core." then
      if let .thmInfo _ := cinfo then
        checked := checked + 1
        let (_, st) := (CollectAxioms.collect name).run env {}
        for ax in st.axioms.toList do
          if !allowedAxioms.contains ax then
            issues := issues.push s!"forbidden kernel axiom in {ns}: {ax}"
  return (checked, issues)

private def declToTestFile (baseDir : System.FilePath) (decl : String) : System.FilePath :=
  let modName :=
    if (decl.splitOn "#").length > 1 then
      (decl.splitOn "#").head!
    else
      let parts := decl.splitOn "."
      String.intercalate "." (parts.take (parts.length - 1))
  baseDir / (String.intercalate "/" (modName.splitOn ".") ++ ".lean")

private def jsonToNat? : Json → Option Nat
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | .str s => s.toNat?
  | _ => none

private def viewMembers (cat : Json) (viewId : Nat) : Std.HashSet Nat := Id.run do
  let mut weaknesses : Std.HashSet Nat := {}
  let mut children : Std.HashMap Nat (Array Nat) := {}
  let entriesArr := (cat.getObjValAs? (Array Json) "entries").toOption.getD #[]
  for e in entriesArr do
    if let .ok eid := e.getObjValAs? Nat "id" then
      weaknesses := weaknesses.insert eid

  for g in (cat.getObjValAs? (Array Json) "groupings").toOption.getD #[] do
    if let .ok gid := g.getObjValAs? Nat "id" then
      for m in (g.getObjValAs? (Array Json) "members").toOption.getD #[] do
        if (m.getObjVal? "View_ID").toOption.bind jsonToNat? == some viewId then
          if let some cid := (m.getObjVal? "CWE_ID").toOption.bind jsonToNat? then
            children := children.insert gid ((children.getD gid #[]).push cid)

  let mut isGraph := false
  let mut pending : Array Nat := #[]
  for v in (cat.getObjValAs? (Array Json) "views").toOption.getD #[] do
    if (v.getObjValAs? Nat "id").toOption == some viewId then
      isGraph := (v.getObjValAs? String "type").toOption == some "Graph"
      for m in (v.getObjValAs? (Array Json) "members").toOption.getD #[] do
        if let some cid := (m.getObjVal? "CWE_ID").toOption.bind jsonToNat? then
          pending := pending.push cid

  if isGraph then
    for e in entriesArr do
      if let .ok eid := e.getObjValAs? Nat "id" then
        for r in (e.getObjValAs? (Array Json) "relationships").toOption.getD #[] do
          if (r.getObjValAs? String "nature").toOption == some "ChildOf" &&
             (r.getObjValAs? Nat "view").toOption == some viewId then
            if let .ok target := r.getObjValAs? Nat "target" then
              children := children.insert target ((children.getD target #[]).push eid)

  let mut seen : Std.HashSet Nat := {}
  while !pending.isEmpty do
    let cid := pending.back!
    pending := pending.pop
    if !seen.contains cid then
      seen := seen.insert cid
      for ch in children.getD cid #[] do
        if !seen.contains ch then
          pending := pending.push ch

  let mut res : Std.HashSet Nat := {}
  for cid in seen do
    if weaknesses.contains cid then
      res := res.insert cid
  return res

private def checkInventoryAudit (baseDir : System.FilePath) : IO (String × Array String) := do
  let invPath := baseDir / "vulnlib" / "cwe" / "inventory.json"
  let catPath := baseDir / "vulnlib" / "cwe" / "catalog.json"
  let mut issues : Array String := #[]
  if !(← invPath.pathExists) then return ("missing inventory.json", #[s!"missing {invPath}"])
  if !(← catPath.pathExists) then return ("missing catalog.json", #[s!"missing {catPath}"])

  let .ok inv := Json.parse (← IO.FS.readFile invPath)
    | return ("invalid inventory.json", #["failed to parse inventory.json"])
  let .ok cat := Json.parse (← IO.FS.readFile catPath)
    | return ("invalid catalog.json", #["failed to parse catalog.json"])

  let .ok covArr := inv.getObjValAs? (Array Json) "coverage"
    | return ("invalid coverage", #["inventory.json missing coverage array"])
  let .ok ppArr := inv.getObjValAs? (Array Json) "parent_proofs"
    | return ("invalid parent_proofs", #["inventory.json missing parent_proofs array"])
  let .ok entriesArr := cat.getObjValAs? (Array Json) "entries"
    | return ("invalid catalog entries", #["catalog.json missing entries array"])

  let mut coveredIds : Std.HashSet Nat := {}
  for entry in covArr do
    match entry.getObjValAs? Nat "id" with
    | .ok cid => coveredIds := coveredIds.insert cid
    | .error _ => issues := issues.push "coverage entry missing numeric id"

  let hwIds := viewMembers cat 1194
  let mut entryStatus : Std.HashMap Nat String := {}
  let mut entryRels : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut swIds : Std.HashSet Nat := {}
  for e in entriesArr do
    let .ok eid := e.getObjValAs? Nat "id" | continue
    let status := (e.getObjValAs? String "status").toOption.getD ""
    entryStatus := entryStatus.insert eid status
    if status != "Deprecated" && !hwIds.contains eid then
      swIds := swIds.insert eid
    let mut childOf : Array (Nat × Nat) := #[]
    for r in (e.getObjValAs? (Array Json) "relationships").toOption.getD #[] do
      if (r.getObjValAs? String "nature").toOption == some "ChildOf" then
        if let (.ok vid, .ok target) := (r.getObjValAs? Nat "view", r.getObjValAs? Nat "target") then
          childOf := childOf.push (vid, target)
    entryRels := entryRels.insert eid childOf

  let mut missingSw := 0
  for cid in swIds do
    if !coveredIds.contains cid then
      missingSw := missingSw + 1
  if missingSw > 0 then
    issues := issues.push s!"missing software CWE coverage: {missingSw}"

  let mut ppMap : Std.HashSet (Nat × Nat × Nat) := {}
  let mut checkedFiles : Std.HashSet String := {}
  let mut missingTestFiles := 0
  for rel in ppArr do
    let .ok child := rel.getObjValAs? Nat "child" | continue
    let .ok parent := rel.getObjValAs? Nat "parent" | continue
    let .ok views := rel.getObjValAs? (Array Nat) "views" | continue
    let .ok transfers := rel.getObjValAs? (Array String) "transfers" | continue
    let .ok boundaries := rel.getObjValAs? (Array String) "boundaries" | continue
    if transfers.isEmpty || boundaries.isEmpty then
      issues := issues.push s!"incomplete parent_proofs {child}->{parent}"
    for v in views do
      ppMap := ppMap.insert (v, child, parent)
    for decl in transfers ++ boundaries do
      let f := declToTestFile baseDir decl
      let fStr := f.toString
      if !checkedFiles.contains fStr then
        checkedFiles := checkedFiles.insert fStr
        if !(← f.pathExists) then
          missingTestFiles := missingTestFiles + 1
  if missingTestFiles > 0 then
    issues := issues.push s!"parent_proofs reference {missingTestFiles} missing VulnologyTests files"

  for vid in [1000, 1003] do
    let mut missingEdges := 0
    for cid in swIds do
      for (rvid, target) in entryRels.getD cid #[] do
        if rvid == vid && entryStatus.getD target "" != "Deprecated" && !ppMap.contains (vid, cid, target) then
          missingEdges := missingEdges + 1
    if missingEdges > 0 then
      issues := issues.push s!"View-{vid} missing parent_proofs: {missingEdges}"

  let swCovered := swIds.size - missingSw
  let summary := s!"Inventory: software={swCovered}/{swIds.size}, total_covered={coveredIds.size}, parent_proofs={ppArr.size}"
  return (summary, issues)

/-- Extract local markdown link targets `](target)` and verify each exists on disk. -/
private def checkReadmeLinks (baseDir : System.FilePath) : IO (Array String) := do
  let mut issues : Array String := #[]
  for fname in ["README.md", "README.zh-CN.md"] do
    let path := baseDir / fname
    if !(← path.pathExists) then
      issues := issues.push s!"missing {fname}"
      continue
    let text ← IO.FS.readFile path
    let parts := text.splitOn "]("
    for seg in parts.tailD [] do
      match seg.splitOn ")" with
      | target :: _ =>
        let t := target.trim
        if !t.isEmpty && !t.startsWith "http://" && !t.startsWith "https://" && !t.startsWith "#" then
          let cleanTarget := (t.splitOn "#").head!
          if !(← (baseDir / cleanTarget).pathExists) then
            issues := issues.push s!"{fname}: broken link '{t}'"
      | [] => pure ()
  return issues

def main : IO UInt32 := do
  let baseDir : System.FilePath := "."
  let dirs ← resolveOleanDirs none

  let (fileCount, srcIssues) ← checkSourceSoundness baseDir
  IO.println s!"Soundness: scanned {fileCount} native Lake Lean files (Vulnology/, VulnologyExamples/, VulnologyTests/)"
  for iss in srcIssues do IO.eprintln s!"FAIL {iss}"

  let (thmCount, axIssues) ← checkAdapterAxioms dirs
  IO.println s!"Kernel axioms: audited {thmCount} theorems in Vulnology.Core & Vulnology.Adapters"
  for iss in axIssues do IO.eprintln s!"FAIL {iss}"

  let (invSummary, invIssues) ← checkInventoryAudit baseDir
  IO.println invSummary
  for iss in invIssues do IO.eprintln s!"FAIL {iss}"

  let linkIssues ← checkReadmeLinks baseDir
  for iss in linkIssues do IO.eprintln s!"FAIL {iss}"

  let totalIssues := srcIssues.size + axIssues.size + invIssues.size + linkIssues.size
  if totalIssues == 0 then
    IO.println "PASS lake lint (sorry=0, axiom=0, unsafe=0, forbidden_kernel_axioms=0, readme_links=ok)"
    return 0
  else
    return 1
