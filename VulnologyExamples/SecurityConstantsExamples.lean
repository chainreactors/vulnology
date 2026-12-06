import Vulnology.CWE.CWE547HardCodedSecurityConstants
import Vulnology.CWE.CWE1106InsufficientSymbolicConstants

namespace CWE.SecurityConstants.Examples

abbrev inlineRole : LiteralConstants.Use Nat String String := ⟨0, "administrator", .literal⟩
abbrev namedRole : LiteralConstants.Use Nat String String := ⟨0, "administrator", .symbolic "DEFAULT_ROLE"⟩
abbrev displayRole : LiteralConstants.Use Nat String String := ⟨1, "administrator", .literal⟩
def critical (site : Nat) : Prop := site = 0
instance : DecidablePred critical := fun site => inferInstanceAs (Decidable (site = 0))

end CWE.SecurityConstants.Examples
