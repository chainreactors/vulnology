import Vulnology.CWE.CommentStyleSource

namespace CWE.Conventions.CommentStyle.Examples

open Source

def file : File := ⟨"example", "go", "revision", "//good\n/* note */\n"⟩
def report : Report := ⟨"witness-comment-spans-source/1", "go", "revision", [⟨0, 6⟩, ⟨7, 17⟩]⟩
def policy : Policy := ⟨"witness-comment-style-policy/1", "example", "go", ["line", "block"], some " "⟩
def invalidReport : Report := { report with comments := [⟨0, 8⟩, ⟨7, 17⟩] }

end CWE.Conventions.CommentStyle.Examples
