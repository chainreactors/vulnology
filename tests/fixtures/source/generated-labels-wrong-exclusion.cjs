"use strict";
Object.defineProperty(exports, "__esModule", { value: true });
exports.caption = caption;
const tslib_1 = require("tslib");
function caption(card) {
    const { code: discarded } = card, visible = tslib_1.__rest(card, ["title"]);
    return visible.title;
}
