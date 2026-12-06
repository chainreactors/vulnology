/** Documentation.
 * @example const ignored = 9;
 */
const raw = `// literal text

next`;

// Line comment
const regex = /\/\*/; // inline comment
const once = regex.test(raw); const twice = !once;
