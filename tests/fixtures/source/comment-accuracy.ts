/* Colors for the étagère. */
/** @witness-return "blue" */
function actual(): string { return "green"; }

/** @witness-return "blue" */
function accurate(): string { return "blue"; }

function undocumented(): string { return "green"; }
