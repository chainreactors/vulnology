"use strict";
Object.defineProperty(exports, "__esModule", { value: true });
exports.remaining = remaining;
const tslib_1 = require("tslib");
function remaining(label) {
    const { first } = label, rest = tslib_1.__rest(label, ["first"]);
    return rest.second;
}
