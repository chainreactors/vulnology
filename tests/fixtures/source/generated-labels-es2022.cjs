"use strict";
Object.defineProperty(exports, "__esModule", { value: true });
exports.remaining = remaining;
function remaining(label) {
    const { first, ...rest } = label;
    return rest.second;
}
