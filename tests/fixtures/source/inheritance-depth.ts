// é shifts the byte offsets of the declared class identities.
interface Named { name: string }
abstract class Root { name = "root"; }
class Mid extends Root {}
class Leaf extends Mid implements Named {}
class Sibling extends Root {}
