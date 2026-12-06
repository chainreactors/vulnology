import Vulnology.CWE.CWE1106InsufficientSymbolicConstants

namespace CWE.SymbolicConstants.Examples

abbrev inlineValue : LiteralConstants.Use Nat String String := ⟨0, "ready", .literal⟩
abbrev namedValue : LiteralConstants.Use Nat String String := ⟨0, "ready", .symbolic "READY"⟩
abbrev unrelated : LiteralConstants.Use Nat String String := ⟨1, "ready", .literal⟩
def evolving (site : Nat) : Prop := site = 0
instance : DecidablePred evolving := fun site => inferInstanceAs (Decidable (site = 0))

end CWE.SymbolicConstants.Examples
