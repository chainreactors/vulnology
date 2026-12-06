import Vulnology.CWE.WebLinkOpener

namespace CWE.WebLinkOpener

def foldedToken (s : String) : String := String.mk (s.toList.map Char.toLower)

/-- For an ordinary HTML anchor activation, noreferrer and noopener isolate a
new context. Modern implicit isolation applies only to _blank without opener.
Reserved current-frame targets can retain a pre-existing opener. -/
def isolatesNew (target : String) (rel : List String) (implicitBlank : Bool) : Bool :=
  let tokens := rel.map foldedToken
  tokens.contains "noreferrer" || tokens.contains "noopener" ||
    (implicitBlank && foldedToken target == "_blank" && !tokens.contains "opener")

end CWE.WebLinkOpener
