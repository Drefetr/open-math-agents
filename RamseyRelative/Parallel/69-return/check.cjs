'use strict'
// Independent finite regression tests. No output is read by Lean.
function check69(log) {
  const requireTrue = (p, message) => { if (!p) throw Error(message) }
  // Vertices 0..3 are F. Vertices 4..6 form the independent set D.
  // The first six edge bits are exactly the possible edges inside F.
  const edges = []
  for (let y = 1; y < 7; ++y) {
    for (let x = 0; x < Math.min(4, y); ++x) edges.push((1 << x) | (1 << y))
  }
  const F = 15, D = 112
  const induced = Array.from({length: 128}, (_, s) =>
    edges.reduce((m, e, i) => (e & s) === e ? m | (1 << i) : m, 0))
  const internal = induced[F]
  const triangles = []
  for (let x = 0; x < 4; ++x) for (let y = x+1; y < 4; ++y) {
    for (let z = y+1; z < 7; ++z) {
      triangles.push(induced[(1 << x) | (1 << y) | (1 << z)])
    }
  }
  let sides = 0, covers = 0, sets = 0, missingBare = 0, missingLink = 0
  const graphs = 1 << edges.length
  for (let g = 0; g < graphs; ++g) {
    let marked = 0, links = 0
    const body = [], present = []
    for (const t of triangles) if ((g & t) === t) {
      marked |= t
      present.push(t)
      if (t & ~internal) links |= t & internal
      else body.push(t)
    }
    const bare = g & ~marked
    // Evaluate ambient safety directly, before considering any side or X.
    let unsafe = 0
    for (let i = 0; i <= F; ++i) {
      const e = induced[D | i]
      if ((e & bare) || present.some(t => (e & t) === t)) unsafe |= 1 << i
    }
    const old = g & internal
    for (let h = old; ; h = (h-1) & old) {
      if (!(bare & internal & ~h) && body.every(t => (h & t) && (h & t) !== t)) {
        ++sides
        for (let x = 0; x <= F; ++x) {
          const rest = F ^ x
          const b = !(bare & ~internal & induced[rest | D])
          const l = !(links & ~h & induced[rest])
          if (!b && !l) continue
          if (b && l) ++covers
          for (let i = rest; ; i = (i-1) & rest) {
            if (!(induced[i] & h)) {
              if (b && l) ++sets
              if (unsafe & (1 << i)) {
                requireTrue(!b || !l, JSON.stringify({g, h, x, i}))
                if (!b) ++missingBare
                if (!l) ++missingLink
              }
            }
            if (!i) break
          }
        }
      }
      if (!h) break
    }
  }
  requireTrue(sets > 0 && missingBare > 0 && missingLink > 0, 'empty control')
  log('independent three roots on seven labels', {graphs, sides, covers, sets})
  log('unsafe sets after dropping one condition', {missingBare, missingLink})

  // A fifth cubic label would give a graph of maximum degree one on five
  // labels, with no independent triple. Test those two properties together.
  const pairs = []
  for (let y = 1; y < 5; ++y) for (let x = 0; x < y; ++x) pairs.push((1 << x) | (1 << y))
  let matchings = 0
  for (let g = 0; g < (1 << pairs.length); ++g) {
    const selected = pairs.filter((_, i) => g & (1 << i))
    if (selected.some((e, i) => selected.some((f, j) => i !== j && (e & f)))) continue
    ++matchings
    requireTrue(pairs.some(p => selected.every(e => e & p)), 'no independent triple')
  }
  log('five-label matchings with independent triple', matchings)
  for (let j = 0; j <= 100000; ++j) {
    const k = Math.floor(j / 3)
    requireTrue(13*k + 4*(j % 3) === 4*j + k, 'iteration at ' + j)
  }
  log('iteration identity for j = 0 through 100000', 'OK')
}
check69((label, result) => console.log(label, JSON.stringify(result)))
