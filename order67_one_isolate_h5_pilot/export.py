"""Recreate the first plain pilot's exact tags and emit its finite Lean check."""

import argparse
from collections import Counter, defaultdict, deque
from functools import cache
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import sys
from typing import NamedTuple


HERE = Path(__file__).resolve().parent
FULL_CLAUSE_SHA256 = "e2a9228437d8c37690c0cfc1721149d2482ea61396bae1dd943d81dd22391c7b"


class PairedRow(NamedTuple):
    support: int
    allowance: int
    complete: bool
    pairs: tuple[int, ...]


class MaskRow(NamedTuple):
    allows: int
    requests: tuple[int, ...]


def semantic_key(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def array(values):
    return "#[" + ",\n  ".join(map(str, values)) + "]"


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def source_index(source):
    return 14 if source == -1 else source


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def directed(source, row, other, target, good):
    if source == -1:
        return True
    excess = 0
    for pair in row.pairs:
        known = (1 << source) | (pair & good)
        shared = known & target.support
        excess += max(0, shared.bit_count() - 2)
        if (other != -1 and known & (1 << other) and shared.bit_count() == 2
                and target.complete and target.allowance == 0
                and all(group & ~good == 0 for group in target.pairs) and shared not in target.pairs):
            return False
    return excess <= target.allowance


def recompute_catalogue(labels):
    """Recover the pre-pair data using the repository's typed graph projection."""
    sys.path.insert(0, str(HERE.parent))
    import Order67FourteenHighMaxTenOneIsolateNoDH5Incidence as incidence
    from Order67FourteenHighMaxTenTwoSpokesTwelveNoDMaskPruning import row_masks
    from Order67TerminalScreen import independent_masks

    graph, kinds = tuple(labels["graph"]), tuple(labels["label"])
    original_pair_domains = incidence.pair_domains
    domain = {}

    def preserve_rows(rows, _):
        domain.update(rows)
        return rows

    incidence.pair_domains = preserve_rows
    try:
        projection = incidence.projection_for(graph, kinds)
    finally:
        incidence.pair_domains = original_pair_domains
    masks = tuple(
        m for m in independent_masks(
            projection.adj, sum(1 << v for v, c in enumerate(projection.lows) if c)
        )
        if 1 <= m.bit_count() <= 5
    )
    @cache
    def pool(required, avoids=0):
        return sum(
            1 << i for i, m in enumerate(masks)
            if m & required == required and not m & avoids
        )

    rows = [(source, row) for source, options in domain.items() for row in options]
    cells = [row_masks(projection, s, row, masks, pool) for s, row in rows]
    return {
        "graph": list(graph),
        "label": list(kinds),
        "low_good_mask": projection.good,
        "masks": list(masks),
        "rows": [dict(source=s, **row._asdict(), **cell._asdict())
                 for (s, row), cell in zip(rows, cells, strict=True)],
        "global_requests": [pool((1 << a) | (1 << b)) for a, b in projection.compulsory_pairs()],
    }


def catalogue_bytes(data):
    return (json.dumps(data, indent=2) + "\n").encode("ascii")


def clause_bytes(clause):
    return (" ".join(map(str, (*clause, 0))) + "\n").encode("ascii")


def reducer_group(item):
    index, (_, tag) = item
    if tag[0] in {"someRow", "globalPool"}:
        return tag[0], index
    return tag[0], tag[2]


def reduce_formula(tagged_clauses, base):
    from pysat.solvers import Solver

    groups = [
        [clause for _, (clause, _) in entries]
        for _, entries in groupby(enumerate(tagged_clauses), key=reducer_group)
    ]

    def core(clause_groups):
        activation = dict(enumerate(clause_groups, base + 1))
        with Solver(name="cadical195") as solver:
            for selector, clauses in activation.items():
                for clause in clauses:
                    solver.add_clause([-selector, *clause])
            if solver.solve(assumptions=list(activation)):
                raise ValueError("The activated witness formula is satisfiable")
            selected = set(solver.get_core())
        return [clause for selector in activation if selector in selected
                for clause in activation[selector]]

    clauses = core([[clause] for clause in core(groups)])
    with Solver(name="glucose42", bootstrap_with=clauses) as solver:
        if solver.solve():
            raise ValueError("The reduced witness formula is satisfiable")
    return [tuple(clause) for clause in clauses]


def pilot_data(root, labels, data, verify_reduction=False):
    blueprint = json.loads(root.with_suffix(".json").read_text(encoding="utf-8"))
    raw = root.with_suffix(".cnf").read_bytes()
    digest = sha256(raw).hexdigest()
    clauses = blueprint["plain"]
    base = blueprint["base"]
    used = {abs(lit) for clause in clauses for lit in clause}
    header = f"p cnf {base} {len(clauses)}\n".encode("ascii")
    if blueprint["requests"] or used != set(range(1, base + 1)) or raw != header + b"".join(map(clause_bytes, clauses)):
        raise ValueError("The archived plain blueprint differs from the DIMACS")
    if labels["cnf_sha256"] != digest:
        raise ValueError("The archived DIMACS hash differs from the label manifest")
    if any(data[field] != labels[field] for field in ["graph", "label"]):
        raise ValueError("The catalogue does not describe the archived high graph")
    graph, kinds, good, masks = data["graph"], data["label"], data["low_good_mask"], data["masks"]
    rows = [(r["source"], PairedRow(r["support"], r["allowance"], r["complete"], tuple(r["pairs"])))
            for r in data["rows"]]
    catalog = [MaskRow(r["allows"], tuple(r["requests"])) for r in data["rows"]]
    global_pools = data["global_requests"]
    all_masks = (1 << len(masks)) - 1
    if (len(masks), len(rows), base, len(clauses)) != (746, 410, 168, 246):
        raise ValueError("Unexpected pilot dimensions")
    if any(not 0 <= b <= all_masks for entry in catalog for b in [entry.allows, *entry.requests]) or any(
        not 0 <= b <= all_masks for b in global_pools
    ):
        raise ValueError("Mask set exceeds the catalogue")
    originals = {
        **{i + 1: ["mask", m] for i, m in enumerate(masks)},
        **{
            len(masks) + i + 1: ["row", source, row._asdict()]
            for i, (source, row) in enumerate(rows)
        },
    }
    originals_by_meaning = {semantic_key(v): i for i, v in originals.items()}
    if len(originals_by_meaning) != len(originals):
        raise ValueError("The original variable catalogue has duplicate meanings")
    dense = {int(i): originals_by_meaning[semantic_key(v)] for i, v in labels["variables"].items()}
    if sorted(dense) != list(range(1, blueprint["base"] + 1)) or len(set(dense.values())) != len(dense):
        raise ValueError("The archived numbering is not a dense injective relabeling")
    live = [[] for _ in range(15)]
    for i, (source, _) in enumerate(rows):
        live[source_index(source)].append(i)
    sources = dict.fromkeys(s for s, _ in rows)
    if {source_index(s) for s in sources} != set(range(15)):
        raise ValueError("Unexpected terminal source catalogue")
    pools = sorted(set(global_pools).union(*(entry.requests for entry in catalog)))
    pool_index = {mask: i for i, mask in enumerate(pools)}
    primary = len(masks) + 1

    def tagged_full():
        for source in sources:
            sid = source_index(source)
            yield [primary + i for i in live[sid]], ("someRow", sid)
        for request in global_pools:
            yield [i + 1 for i in vertices(request)], ("globalPool", pool_index[request])
        for i, ((source, _), entry) in enumerate(zip(rows, catalog, strict=True)):
            sid, active = source_index(source), primary + i
            for m in vertices(all_masks & ~entry.allows):
                yield [-active, -(m + 1)], ("disallowedMask", sid, i, m)
            for request in entry.requests:
                yield [-active, *(m + 1 for m in vertices(request & entry.allows))], (
                    "localPool", sid, i, pool_index[request]
                )
        for i, (source, row) in enumerate(rows):
            for j in range(i + 1, len(rows)):
                other, target = rows[j]
                if source != other and not (
                    directed(source, row, other, target, good)
                    and directed(other, target, source, row, good)
                ):
                    yield [-(primary + i), -(primary + j)], (
                        "incompatibleRows", source_index(source), i, source_index(other), j
                    )

    archived_clauses = [
        tuple(dense[abs(lit)] if lit > 0 else -dense[abs(lit)] for lit in clause)
        for clause in blueprint["plain"]
    ]
    if verify_reduction and reduce_formula(tagged_full(), len(originals)) != archived_clauses:
        raise ValueError("The regenerated solver core differs from the archived reduction")
    needed = set(archived_clauses)
    available = defaultdict(deque)
    full_hash = sha256()
    count = 0
    for derived, tag in tagged_full():
        full_hash.update(clause_bytes(derived))
        count += 1
        if tuple(derived) in needed:
            available[tuple(derived)].append(tag)
    if count != 124504 or full_hash.hexdigest() != FULL_CLAUSE_SHA256:
        raise ValueError("The ordered full formula differs from the pilot")
    tags = []
    for clause in archived_clauses:
        if not available[clause]:
            raise ValueError("An archived clause has no remaining matching full occurrence")
        tags.append(available[clause].popleft())
    dense_codes = []
    for i in range(1, len(dense) + 1):
        old = dense[i]
        if old <= len(masks):
            dense_codes.append(old - 1)
        else:
            row = old - primary
            dense_codes.append(len(masks) + len(rows) * source_index(rows[row][0]) + row)

    return (digest, graph, kinds, good, masks, rows, live, catalog, pools,
            pool_index, global_pools, dense_codes, blueprint["plain"], tags, count)


def lrat_actions(raw):
    """Decode the binary RUP-and-deletion trace into Lean action literals."""
    offset = 0

    def byte():
        nonlocal offset
        if offset == len(raw):
            raise ValueError("Truncated LRAT trace")
        result = raw[offset]
        offset += 1
        return result

    def signed():
        value = 0
        for shift in range(0, 35, 7):
            b = byte()
            if not b or (shift == 28 and b > 15):
                raise ValueError("Invalid LRAT signed integer")
            value |= (b & 127) << shift
            if b < 128:
                magnitude = value >> 1
                if not magnitude:
                    raise ValueError("Zero LRAT integer in a nonzero field")
                return -magnitude if value & 1 else magnitude
        raise ValueError("Overflow in LRAT signed integer")

    def zero_terminated():
        while offset < len(raw) and raw[offset] != 0:
            yield signed()
        if byte() != 0:
            raise ValueError("Missing LRAT list terminator")

    def vector(items):
        return "#" + lean_list(items)

    while offset < len(raw):
        action = byte()
        if action == ord("d"):
            ids = list(zero_terminated())
            if any(i < 1 for i in ids):
                raise ValueError("A deletion requires positive LRAT IDs")
            yield f".del {vector(ids)}"
        elif action == ord("a"):
            ident = signed()
            clause = list(zero_terminated())
            hints = list(zero_terminated())
            if ident < 1 or any(i < 1 for i in hints):
                raise ValueError("Expected a positive LRAT ID and RUP-only hints")
            if clause:
                yield f".addRup {ident} {vector(clause)} {vector(hints)}"
            else:
                yield f".addEmpty {ident} {vector(hints)}"
        else:
            raise ValueError("Unexpected binary LRAT action")


def render(data, trace):
    (digest, graph, kinds, good, masks, rows, live, catalog, pools, pool_index,
     global_pools, dense_codes, clauses, tags, full_count) = data
    row_data = array(
        f"⟨{row.support}, {row.allowance}, {str(row.complete).lower()}, {lean_list(row.pairs)}⟩"
        for _, row in rows
    )
    lean_tags = array(
        f".{name} {' '.join(map(str, fields))}" for name, *fields in tags
    )
    lean_clauses = array(
        lean_list(f"({abs(lit)}, {str(lit > 0).lower()})" for lit in clause) for clause in clauses
    )
    return f'''import Order67MaskWitnessCNFCheck
import Order67SequentialLRAT
import Std.Tactic.BVDecide.LRAT.Parser
import order67_one_isolate_h5_pilot.RupReplay

/-! Fixed degree-five plain pilot, with the complete pre-pair catalogue.
DIMACS SHA-256 `{digest}`.
Binary LRAT SHA-256 `{sha256(trace).hexdigest()}`.
The ordered replay recovers {full_count} full clauses and {len(clauses)} archived clauses. -/

namespace Erdos151.Order67.H5PilotClauseCheck

open Std.Sat Std.Tactic.BVDecide.LRAT

abbrev Source := Fin 15
abbrev Row := Fin {len(rows)}
abbrev Mask := Fin {len(masks)}
abbrev Var := MaskWitnessVar Source Row Mask

def bareGraph : List Nat := {lean_list(graph)}
def spokeCounts : List Nat := {lean_list(kinds)}
def physicalMasks : Array Nat := {array(masks)}

private structure RowData where
  support : Nat
  allowance : Nat
  complete : Bool
  pairs : List Nat
deriving Inhabited

private def rows : Array RowData := {row_data}
private def live : Array (List Row) := {array(lean_list(rs) for rs in live)}
private def allowedBits : Array Nat := {array(entry.allows for entry in catalog)}
private def requestBits : Array Nat := {array(pools)}
private def localPoolIds : Array (List Nat) := {array(lean_list(pool_index[q] for q in entry.requests) for entry in catalog)}
private def globalPoolIds : List Nat := {lean_list(pool_index[q] for q in global_pools)}

private def maskSet (bits : Nat) : Finset Mask :=
  Finset.univ.filter fun m : Mask => bits.testBit m.val

private def request (i : Nat) : Finset Mask := maskSet requestBits[i]!

def projection : MaskProjection Source Row Mask where
  sources := Finset.univ
  maskUniverse := Finset.univ
  liveRows := fun s => live[s.val]!.toFinset
  allows := fun r => maskSet allowedBits[r.val]!
  globalRequests := (globalPoolIds.map request).toFinset
  localRequests := fun r => (localPoolIds[r.val]!.map request).toFinset

private def good : Nat := {good}

private def hits (m : Nat) : Nat := (List.range 14).countP m.testBit

private def directed (s : Source) (r : Row) (t : Source) (q : Row) : Bool := Id.run do
  if s.val == 14 then return true
  let sender := rows[r.val]!
  let receiver := rows[q.val]!
  let mut excess := 0
  for pair in sender.pairs do
    let known := (1 <<< s.val) ||| (pair &&& good)
    let shared := known &&& receiver.support
    let count := hits shared
    excess := excess + (count - 2)
    if t.val != 14 && known.testBit t.val && count == 2 && receiver.complete &&
        receiver.allowance == 0 && receiver.pairs.all (fun group => group &&& good == group) &&
        !receiver.pairs.contains shared then
      return false
  return decide (excess ≤ receiver.allowance)

def compatible (s : Source) (r : Row) (t : Source) (q : Row) : Bool :=
  directed s r t q && directed t q s r

private def originalCode : Var → Nat
  | .inl (s, r) => {len(masks)} + {len(rows)} * s.val + r.val
  | .inr m => m.val

private def archivedCodes : Array Nat := {array(dense_codes)}

private def renumber (code : Nat) : Nat :=
  match archivedCodes.findIdx? (· == code) with
  | some i => i + 1
  | none => archivedCodes.size + 1 + code

def label (v : Var) : Nat := renumber (originalCode v)

private theorem originalCode_injective : Function.Injective originalCode := by
  intro a b h
  cases a with
  | inl a =>
    rcases a with ⟨s, r⟩
    cases b with
    | inl b =>
      rcases b with ⟨t, q⟩
      have hr := r.isLt
      have hq := q.isLt
      change {len(masks)} + {len(rows)} * s.val + r.val = {len(masks)} + {len(rows)} * t.val + q.val at h
      have hs : s = t := Fin.ext (by omega)
      have hrow : r = q := Fin.ext (by omega)
      simp [hs, hrow]
    | inr m =>
      have hm := m.isLt
      change {len(masks)} + {len(rows)} * s.val + r.val = m.val at h
      omega
  | inr m =>
    cases b with
    | inl b =>
      rcases b with ⟨t, q⟩
      have hm := m.isLt
      change m.val = {len(masks)} + {len(rows)} * t.val + q.val at h
      omega
    | inr n => exact congrArg Sum.inr (Fin.ext h)

private theorem archive_hit {{code i : Nat}} (h : archivedCodes.findIdx? (· == code) = some i) :
    ∃ hi : i < archivedCodes.size, archivedCodes[i] = code := by
  obtain ⟨hi, hc, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hi, eq_of_beq hc⟩

private theorem renumber_injective : Function.Injective renumber := by
  intro a b h
  cases ha : archivedCodes.findIdx? (· == a) with
  | none =>
    cases hb : archivedCodes.findIdx? (· == b) with
    | none => simpa [renumber, ha, hb] using h
    | some j =>
      obtain ⟨hj, _⟩ := archive_hit hb
      simp only [renumber, ha, hb] at h
      omega
  | some i =>
    obtain ⟨hi, hA⟩ := archive_hit ha
    cases hb : archivedCodes.findIdx? (· == b) with
    | none =>
      simp only [renumber, ha, hb] at h
      omega
    | some j =>
      have he : i = j := by simpa [renumber, ha, hb] using h
      subst j
      obtain ⟨_, hB⟩ := archive_hit hb
      exact hA.symm.trans hB

theorem label_injective : Function.Injective label :=
  renumber_injective.comp originalCode_injective

def formula : CNF Nat := ⟨{lean_clauses}⟩

private inductive CompactTag where
  | someRow (s : Source)
  | disallowedMask (s : Source) (r : Row) (m : Mask)
  | globalPool (i : Nat)
  | localPool (s : Source) (r : Row) (i : Nat)
  | incompatibleRows (s : Source) (r : Row) (t : Source) (q : Row)

private def compactTags : Array CompactTag := {lean_tags}

private def CompactTag.witness : CompactTag → MaskWitnessClauseTag Source Row Mask
  | .someRow s => .someRow s
  | .disallowedMask s r m => .disallowedMask s r m
  | .globalPool i => .globalPool (request i)
  | .localPool s r i => .localPool s r (request i)
  | .incompatibleRows s r t q => .incompatibleRows s r t q

def tags : Array (MaskWitnessClauseTag Source Row Mask) := compactTags.map CompactTag.witness

private def covers (clause : CNF.Clause Nat) (bits : Nat) : Bool :=
  (List.range {len(masks)}).all fun i =>
    if bits.testBit i then decide ((renumber i, true) ∈ clause) else true

private theorem covers_hit {{clause : CNF.Clause Nat}} {{bits : Nat}} {{m : Mask}}
    (h : covers clause bits = true) (hm : bits.testBit m.val = true) :
    (label (.inr m), true) ∈ clause := by
  have hAt := List.all_eq_true.mp h m.val (List.mem_range.mpr m.isLt)
  simpa [hm, label, originalCode] using hAt

private def fastCheck (clause : CNF.Clause Nat) : CompactTag → Bool
  | .someRow s => decide (∀ r ∈ live[s.val]!, (label (.inl (s, r)), true) ∈ clause)
  | .disallowedMask s r m => decide (r ∈ live[s.val]! ∧
      allowedBits[r.val]!.testBit m.val = false ∧
      (label (.inl (s, r)), false) ∈ clause ∧ (label (.inr m), false) ∈ clause)
  | .globalPool i => decide (i ∈ globalPoolIds ∧ covers clause requestBits[i]! = true)
  | .localPool s r i => decide (r ∈ live[s.val]! ∧ i ∈ localPoolIds[r.val]! ∧
      (label (.inl (s, r)), false) ∈ clause ∧
      covers clause (requestBits[i]! &&& allowedBits[r.val]!) = true)
  | .incompatibleRows s r t q => decide (r ∈ live[s.val]! ∧ q ∈ live[t.val]! ∧
      s ≠ t ∧ compatible s r t q = false ∧
      (label (.inl (s, r)), false) ∈ clause ∧ (label (.inl (t, q)), false) ∈ clause)

private theorem fastCheck_sound {{clause : CNF.Clause Nat}} {{tag : CompactTag}}
    (h : fastCheck clause tag = true) :
    checkMaskWitnessClause projection compatible label clause tag.witness = true := by
  cases tag <;> simp only [fastCheck, CompactTag.witness, checkMaskWitnessClause,
    decide_eq_true_eq] at h ⊢
  case someRow s =>
    exact ⟨Finset.mem_univ _, fun r hr => h r (List.mem_toFinset.mp hr)⟩
  case disallowedMask s r m =>
    obtain ⟨hr, hm, hrLit, hmLit⟩ := h
    refine ⟨Finset.mem_univ _, List.mem_toFinset.mpr hr, Finset.mem_univ _, ?_, hrLit, hmLit⟩
    simp [projection, maskSet, hm]
  case globalPool i =>
    obtain ⟨hi, hCover⟩ := h
    refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (f := request) hi), fun m _ hm => ?_⟩
    exact covers_hit hCover (by simpa [request, maskSet] using hm)
  case localPool s r i =>
    obtain ⟨hr, hi, hrLit, hCover⟩ := h
    refine ⟨Finset.mem_univ _, List.mem_toFinset.mpr hr,
      List.mem_toFinset.mpr (List.mem_map_of_mem (f := request) hi), hrLit, fun m _ hm ha => ?_⟩
    have hm' : requestBits[i]!.testBit m.val = true := by simpa [request, maskSet] using hm
    have ha' : allowedBits[r.val]!.testBit m.val = true := by simpa [projection, maskSet] using ha
    exact covers_hit hCover (by simp [Nat.testBit_and, hm', ha'])
  case incompatibleRows s r t q =>
    obtain ⟨hr, hq, hne, hCompat, hrLit, hqLit⟩ := h
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, List.mem_toFinset.mpr hr,
      List.mem_toFinset.mpr hq, hne, hCompat, hrLit, hqLit⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 0 in
private theorem fastAccepted :
    (formula.clauses.zip compactTags).all (fun (c, tag) => fastCheck c tag) = true := by
  decide +kernel

private theorem liftFast {{f : CNF Nat}} {{rawTags : Array CompactTag}}
    (hSize : f.clauses.size = rawTags.size)
    (hFast : (f.clauses.zip rawTags).all (fun (c, tag) => fastCheck c tag) = true) :
    checkMaskWitnessCNF projection compatible label f (rawTags.map CompactTag.witness) = true := by
  simp only [checkMaskWitnessCNF, Bool.and_eq_true_iff, decide_eq_true_eq, Array.size_map]
  refine ⟨hSize, ?_⟩
  rw [Array.all_eq_true_iff_forall_mem, Array.forall_mem_iff_forall_getElem]
  intro i hi
  simp only [Array.getElem_zip, Array.getElem_map]
  apply fastCheck_sound
  have hi' : i < (f.clauses.zip rawTags).size := by simpa using hi
  have hAt := Array.all_eq_true_iff_forall_mem.mp hFast _ (Array.getElem_mem hi')
  simpa only [Array.getElem_zip] using hAt

theorem accepted : checkMaskWitnessCNF projection compatible label formula tags = true :=
  liftFast (by decide +kernel) fastAccepted

theorem sat_of_realization {{actual : Finset Mask}} {{chosen : Source → Row}}
    (hReal : MaskRealizes projection actual chosen)
    (hCompat : ∀ s ∈ projection.sources, ∀ t ∈ projection.sources, s ≠ t →
      compatible s (chosen s) t (chosen t) = true) :
    formula.Sat (maskWitnessAssignment label actual chosen) :=
  checkMaskWitnessCNF_sat accepted label_injective hReal hCompat

def trace : Array IntAction := {array(lrat_actions(trace))}

set_option maxRecDepth 12288 in
set_option maxHeartbeats 0 in
theorem lrat_checked : H5RupReplay.check formula trace = true := by
  decide +kernel

theorem no_compatible_realization : ¬ ∃ (actual : Finset Mask) (chosen : Source → Row),
    MaskRealizes projection actual chosen ∧
      ∀ s ∈ projection.sources, ∀ t ∈ projection.sources, s ≠ t →
        compatible s (chosen s) t (chosen t) = true := by
  rintro ⟨actual, chosen, hReal, hCompat⟩
  let assignment := maskWitnessAssignment label actual chosen
  have hSat : formula.Sat assignment := sat_of_realization hReal hCompat
  have hUnsat := H5RupReplay.check_sound formula trace lrat_checked assignment
  simp [CNF.Sat, hUnsat] at hSat

#print axioms label_injective
#print axioms accepted
#print axioms lrat_checked
#print axioms no_compatible_realization

end Erdos151.Order67.H5PilotClauseCheck

open Std.Tactic.BVDecide.LRAT in
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the archived binary LRAT path")
  let parsed ← loadLRATProof (System.FilePath.mk path)
  if lratProofToString parsed != lratProofToString Erdos151.Order67.H5PilotClauseCheck.trace then
    throw (IO.userError "The archived LRAT differs from the reflected trace")
  if !check parsed (Erdos151.Order67.zeroIndexed Erdos151.Order67.H5PilotClauseCheck.formula) then
    throw (IO.userError "The standard LRAT checker rejected the archived trace")
  IO.println "Lean kernel checked the finite exclusion and independently replayed the archived LRAT"
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the generated Lean source")
    parser.add_argument("--verify-reduction", action="store_true",
                        help="reproduce the archived clause reduction using PySAT")
    catalogue_mode = parser.add_mutually_exclusive_group()
    catalogue_mode.add_argument("--verify-projection", action="store_true",
                                help="recompute the catalogue using the repository graph modules")
    catalogue_mode.add_argument("--write-catalogue", action="store_true",
                                help="write a freshly recomputed catalogue")
    args = parser.parse_args()
    root = HERE / "case-001"
    labels = json.loads(root.with_suffix(".labels.json").read_text(encoding="utf-8"))
    catalogue = root.with_suffix(".catalogue.json")
    if args.verify_projection or args.write_catalogue:
        recomputed = catalogue_bytes(recompute_catalogue(labels))
        if args.write_catalogue:
            catalogue.write_bytes(recomputed)
        elif catalogue.read_bytes() != recomputed:
            raise ValueError("The archived catalogue differs from the graph projection")
    catalogue_raw = catalogue.read_bytes()
    data = pilot_data(root, labels, json.loads(catalogue_raw), args.verify_reduction)
    trace = root.with_suffix(".lrat").read_bytes()
    lean = render(data, trace).encode("utf-8")
    output = HERE / "Order67H5PilotClauseCheck.lean"
    if args.check:
        if output.read_bytes() != lean:
            raise ValueError("The generated Lean replay differs from its saved source")
    else:
        output.write_bytes(lean)
    digest, _, _, _, masks, rows, _, _, _, _, _, codes, clauses, tags, full_count = data
    print(json.dumps({
        "cnf_sha256": digest,
        "lrat_sha256": sha256(trace).hexdigest(),
        "catalogue_sha256": sha256(catalogue_raw).hexdigest(),
        "lean_sha256": sha256(lean).hexdigest(),
        "full_clauses": full_count,
        "full_clauses_sha256": FULL_CLAUSE_SHA256,
        "masks": len(masks),
        "rows": len(rows),
        "archive_variables": len(codes),
        "archive_clauses": len(clauses),
        "tag_counts": dict(Counter(tag[0] for tag in tags)),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
