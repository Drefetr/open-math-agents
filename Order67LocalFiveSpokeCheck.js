"use strict";

const assert = require("node:assert/strict");

// Necessary bare-high search for a fixed local (9,5) high and its two
// degree-eight spokes. Vertex order: y, p, q, a, b, then eight outside highs.
const Y = 95;
const X = 86;
const Z = 85;
const F = 76;
const R = 66;
const D = 94;
const W4 = 84;
const F4 = 74;
const all = (1 << 13) - 1;
const population = new Uint8Array(1 << 13);
for (let i = 1; i <= all; i++) population[i] = population[i >> 1] + (i & 1);

function vertices(mask) {
    const result = [];
    for (; mask; mask &= mask - 1) result.push(31 - Math.clz32(mask & -mask));
    return result;
}

const smallRows = [
    [Y, Y, Y, Y, X], [Y, Y, Y, Y, Z], [Y, Y, Y, D, X], [Y, Y, Y, Y, Y],
];
const largeRowsFour = [
    [Y, Y, D, F, F, X], [Y, Y, D, R, X, X],
    [Y, Y, W4, F, X, X], [Y, Y, F4, X, X, X],
];
const largeRowsFive = [
    [Y, Y, D, Z, F, F], [Y, Y, W4, Z, F, X], [Y, Y, F4, Z, X, X],
];
function rowData(row) {
    return {
        row,
        deficit: row.reduce((sum, type) => sum + 6 - type % 10, 0),
        bare: row.reduce((sum, type) => sum + Math.floor(type / 10), 0),
    };
}

const terminalRows = new Map([
    ['2:0', [...largeRowsFour, ...largeRowsFive].map(rowData)],
    ['3:0', smallRows.map(rowData)],
    ['3:1', largeRowsFour.map(rowData)],
]);
function degree(type) {
    return Math.floor(type / 10) - type % 10;
}

function pureType(type) {
    return Math.floor(type / 10) === 9 || type === X;
}

function supportsAtDegreeEightSpoke(a, c, adj) {
    const old = adj[a];
    const results = [];
    const extras = c === 3 ? [-1, ...vertices(all & ~(old | (1 << a)))] : [-1];
    for (const extra of extras) {
        if (extra >= 0 && (adj[extra] & old)) continue;
        const mask = extra < 0 ? old : old | (1 << extra);
        const count = population[mask];
        let shortfall = 0;
        let excess = 0;
        for (const b of vertices(all & ~(mask | (1 << a)))) {
            const h = population[adj[b] & mask];
            shortfall += Math.max(0, 2 - h);
            excess += Math.max(0, h - 2);
        }
        for (const spec of terminalRows.get(`${c}:${extra < 0 ? 0 : 1}`)) {
            if (shortfall > 13 - count - c - spec.deficit) continue;
            if (excess > spec.bare - (19 + 5 * count)) continue;
            results.push({mask, extra, ...spec});
        }
    }
    return results;
}

function matchTerminal(term, types, adj, record) {
    const group = vertices(term.mask);
    const counts = new Map();
    for (const type of term.row) counts.set(type, (counts.get(type) ?? 0) + 1);
    function seek(i) {
        if (i === group.length) return record();
        const a = group[i];
        for (const [type, left] of counts) {
            if (!left || (types[a] && types[a] !== type)) continue;
            if (degree(type) !== population[adj[a]]) continue;
            if (a === term.extra && pureType(type)) continue;
            const previous = types[a];
            types[a] = type;
            counts.set(type, left - 1);
            if (seek(i + 1)) return true;
            counts.set(type, left);
            types[a] = previous;
        }
        return false;
    }
    return seek(0);
}

const allContactChoices = [0, 1, 2, 4, 8, 3, 5, 6, 9, 10, 12];

function countCase(cp, cq, ca, cb) {
    const counts = {patterns: 0, graphs: 0, jointlyTyped: 0, survive: 0};
    const startingDegrees = [7 - cp, 7 - cq, 8 - ca, 8 - cb];
    const labels = [];
    const partials = [];

    function examine(adj) {
        counts.graphs++;
        const pTerms = supportsAtDegreeEightSpoke(1, cp, adj);
        if (!pTerms.length) return;
        const qTerms = supportsAtDegreeEightSpoke(2, cq, adj);
        if (!qTerms.length) return;
        let typed = false;
        let survive = false;
        for (const pTerm of pTerms) for (const qTerm of qTerms) {
            const types = [Y, 80 + cp, 80 + cq, 90 + ca, 90 + cb, ...Array(8).fill(0)];
            matchTerminal(pTerm, types, adj,
                () => matchTerminal(qTerm, types, adj, () => {
                    typed = true;
                    const maxSix = types.filter((type, a) =>
                        type ? type % 10 === 6 : population[adj[a]] <= 2).length;
                    survive ||= maxSix >= 2;
                    partials.push({
                        adj: adj.map(vertices), types: types.slice(),
                        p: vertices(pTerm.mask), q: vertices(qTerm.mask),
                        pExtra: pTerm.extra, qExtra: qTerm.extra, maxSix,
                    });
                    return false;
                }));
        }
        if (typed) counts.jointlyTyped++;
        if (survive) counts.survive++;
    }

    function graphs() {
        counts.patterns++;
        const adj = [30, 1, 1, 1, 1, ...Array(8).fill(0)];
        const edges = [];
        for (let a = 0; a < 8; a++) {
            for (const b of vertices(labels[a])) {
                adj[a + 5] |= 1 << (b + 1);
                adj[b + 1] |= 1 << (a + 5);
            }
            for (let b = 0; b < a; b++) {
                if (!(labels[a] & labels[b])) edges.push([a + 5, b + 5]);
            }
        }
        function add(i) {
            if (i === edges.length) {
                examine(adj);
                return;
            }
            add(i + 1);
            const [a, b] = edges[i];
            if (adj[a] & adj[b]) return;
            adj[a] |= 1 << b;
            adj[b] |= 1 << a;
            add(i + 1);
            adj[a] ^= 1 << b;
            adj[b] ^= 1 << a;
        }
        add(0);
    }

    function pattern(min, remaining, shortfall) {
        if (labels.length === 8) {
            if (!shortfall && remaining.every(n => n === 0)) graphs();
            return;
        }
        for (let choice = min; choice < allContactChoices.length; choice++) {
            const label = allContactChoices[choice];
            const lost = 2 - population[label];
            if (lost > shortfall) continue;
            const next = remaining.map((n, i) => n - ((label >> i) & 1));
            if (next.some(n => n < 0)) continue;
            labels.push(label);
            pattern(choice, next, shortfall - lost);
            labels.pop();
        }
    }
    pattern(0, startingDegrees, 16 - startingDegrees.reduce((a, b) => a + b));
    return {counts, partials};
}

const cases = [
    [[2, 3, 5, 5], 28, 73600, 0],
    [[2, 3, 5, 4], 10, 9632, 0],
    [[3, 3, 5, 5], 68, 825250, 2],
    [[3, 3, 5, 4], 36, 275712, 0],
    [[3, 3, 5, 3], 10, 9632, 0],
    [[3, 3, 4, 4], 15, 203712, 0],
];
const requested = process.argv[2];
assert.ok(requested === undefined || cases.some(([values]) => values.join("") === requested));
for (const [values, patterns, graphs, jointlyTyped] of cases) {
    if (requested !== undefined && values.join("") !== requested) continue;
    const result = countCase(...values);
    assert.deepEqual(result.counts, {patterns, graphs, jointlyTyped, survive: 0});
    console.log(JSON.stringify({values, ...result}));
}
