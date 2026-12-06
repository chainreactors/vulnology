namespace CWE.ClassRelations

/-- A resolved reference in a class to a class, its method, or its member.
The target is the declaring class, not a possibly equal spelling. -/
structure Reference (Class Site : Type) where
  owner : Class
  target : Class
  site : Site

/-- A direct data-member access in a method. `targetOwner` declares the field;
calling another class's method does not itself supply this event. -/
structure DataMemberAccess (Class Method Member Site : Type) where
  owner : Class
  targetOwner : Class
  method : Method
  member : Member
  site : Site

end CWE.ClassRelations
