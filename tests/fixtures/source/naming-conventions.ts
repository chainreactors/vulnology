// Naming policy is per declaration kind.
interface ProperType {}
type OtherAlias = ProperType;
const allowed_binding = 1;
function doTask() { const notInScope = 0; return notInScope; }
