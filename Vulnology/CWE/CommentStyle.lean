import Vulnology.Mod.SourceConventions
import Vulnology.CWE.CommentInventory

namespace CWE.Conventions.CommentStyle

structure Standard where
  scope : String
  language : String
  allowed : List Form
  openingPrefix : Option String

def Standard.mismatches (standard : Standard) (inventory : Inventory) : List Nat :=
  inventory.comments.filterMap fun comment =>
    if comment.form ∉ standard.allowed || !(standard.openingPrefix.all (fun required => comment.body.take required.length == required.toList)) then
      some comment.site
    else none

def Standard.rule (standard : Standard) : Rule Inventory Nat Unit :=
  ⟨"comment-style", .comments, fun inventory => inventory.scope == standard.scope && inventory.language == standard.language,
    fun inventory => .ok (standard.mismatches inventory)⟩


end CWE.Conventions.CommentStyle
