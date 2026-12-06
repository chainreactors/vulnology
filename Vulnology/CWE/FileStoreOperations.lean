import Vulnology.CWE.FileInformationRuntime

/-! Narrow checked mutations of the authoritative finite filesystem. Path
resolution, aliases, permission decisions and replacement remain owned by
FileInformationRuntime. Operations return one complete Store or a typed error;
there is no policy default, disclosure admission, second walker or runner. -/
namespace CWE.FileStoreOperations

inductive Failure where
  | file (reason : FileInformationRuntime.Failure)
  | inconsistentResource | notLeaf | directoryRemoval | rootRemoval
  deriving DecidableEq

/-- Internal product writes reuse only path resolution, canonical writability
and replacement. Old disclosure/source-intent admission is intentionally not
part of a plain storage operation. External actor access is checked separately. -/
def writeFile (routes : List (FileInformationRuntime.Path × FileInformationRuntime.Route))
    (writable : List (FileInformationRuntime.Path × Bool))
    (store : FileInformationRuntime.Store) (path : FileInformationRuntime.Path)
    (body : FileInformationRuntime.Body) : Except Failure FileInformationRuntime.Store := do
  let actual ← (FileInformationRuntime.resolveWithRoutes routes store path).mapError Failure.file
  if actual.node.body = .directory ∨ body = .directory then throw (.file .notFile)
  (FileInformationRuntime.permissionToWriteWith writable actual.canonical).mapError Failure.file
  pure (FileInformationRuntime.replace store actual.node.id body)

/-- Creation still uses the existing walker and canonical store. The declared
new route must resolve to precisely the actual created node, not another alias. -/
def createFile (routes : List (FileInformationRuntime.Path × FileInformationRuntime.Route))
    (writable : List (FileInformationRuntime.Path × Bool))
    (store : FileInformationRuntime.Store) (directory : FileInformationRuntime.Path)
    (name id : Nat) (body : FileInformationRuntime.Body) : Except Failure FileInformationRuntime.Store := do
  let parent ← (FileInformationRuntime.resolveWithRoutes routes store directory).mapError Failure.file
  if parent.node.body ≠ .directory then throw (.file .notDirectory)
  if body = .directory then throw (.file .notFile)
  (FileInformationRuntime.permissionToWriteWith writable parent.canonical).mapError Failure.file
  if store.any (fun node => node.id == id) then throw (.file .duplicateNode)
  if (FileInformationRuntime.directoryValues store parent.node).contains name then throw (.file .duplicateName)
  let created : FileInformationRuntime.Node := ⟨id,some parent.node.id,name,body⟩
  let next := store ++ [created]
  let actual ← (FileInformationRuntime.resolveWithRoutes routes next (parent.canonical ++ [name])).mapError Failure.file
  if actual.canonical ≠ parent.canonical ++ [name] ∨ actual.node ≠ created then throw .inconsistentResource
  pure next

/-- Deletion resolves aliases to the current authoritative node, checks the
actual canonical leaf's writability, and removes only that node. Open handles
are retained; subsequent old reads fail existing nodeById, not a cached copy. -/
def removeLeaf (routes : List (FileInformationRuntime.Path × FileInformationRuntime.Route))
    (writable : List (FileInformationRuntime.Path × Bool))
    (store : FileInformationRuntime.Store) (path : FileInformationRuntime.Path) :
    Except Failure FileInformationRuntime.Store := do
  let actual ← (FileInformationRuntime.resolveWithRoutes routes store path).mapError Failure.file
  if actual.node.id = 0 then throw .rootRemoval
  if actual.node.body = .directory then throw .directoryRemoval
  if store.any (fun node => node.parent == some actual.node.id) then throw .notLeaf
  (FileInformationRuntime.permissionToWriteWith writable actual.canonical).mapError Failure.file
  pure (store.filter fun node => node.id != actual.node.id)

end CWE.FileStoreOperations
