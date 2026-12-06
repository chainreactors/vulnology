import Vulnology.Theories.Material
import Vulnology.CWE.EjbDeployment
import Vulnology.Theories.SourceXmlTags

namespace CWE.EJBDeployment.Descriptor

structure Group where
  roles : List String
  methods : List Pattern
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  dtdRevision : String
  validatorRevision : String
  bean : String
  home : Option String
  remote : Option String
  localHome : Option String
  localView : Option String
  implementation : String
  key : String
  roles : List String
  groups : List Group
  excluded : List Pattern
  deriving Lean.FromJson

open SourceXML (Content wrap leaf)

private def patternXML (p : Pattern) : Content :=
  wrap "method" (leaf "ejb-name" p.bean ++ p.view.toList.flatMap (fun view =>
    leaf "method-intf" (match view with | .Remote => "Remote" | .Local => "Local")) ++
    leaf "method-name" p.name ++ p.params.toList.flatMap (fun args =>
      wrap "method-params" (args.flatMap (leaf "method-param"))))

private def groupXML (g : Group) : Content :=
  wrap "method-permission" ((if g.roles.isEmpty then wrap "unchecked" [] else g.roles.flatMap (leaf "role-name")) ++
    g.methods.flatMap patternXML)

def Report.sourceMatches (r : Report) (source : String) : Bool :=
  let component := leaf "ejb-name" r.bean ++ r.home.toList.flatMap (leaf "home") ++ r.remote.toList.flatMap (leaf "remote") ++
    r.localHome.toList.flatMap (leaf "local-home") ++ r.localView.toList.flatMap (leaf "local") ++
    leaf "ejb-class" r.implementation ++ leaf "persistence-type" "Bean" ++ leaf "prim-key-class" r.key ++ leaf "reentrant" "False"
  let security := r.roles.flatMap (fun name => wrap "security-role" (leaf "role-name" name)) ++ r.groups.flatMap groupXML ++
    (if r.excluded.isEmpty then [] else wrap "exclude-list" (r.excluded.flatMap patternXML))
  let dtd := SourceXML.PublicDoctype.mk "ejb-jar" "-//Sun Microsystems, Inc.//DTD Enterprise JavaBeans 2.0//EN"
    "http://java.sun.com/dtd/ejb-jar_2_0.dtd"
  SourceXML.matchesContent source (some dtd) (wrap "ejb-jar" (wrap "enterprise-beans" (wrap "entity" component) ++
    wrap "assembly-descriptor" security))

def Report.permissions (r : Report) : Permissions :=
  ⟨r.groups.flatMap (fun group => group.methods.flatMap fun m =>
    if group.roles.isEmpty then [⟨m,.everyone⟩] else group.roles.map (fun role => ⟨m,.role role⟩)),r.excluded⟩

end CWE.EJBDeployment.Descriptor
