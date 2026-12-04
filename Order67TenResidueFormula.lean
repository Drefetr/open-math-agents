import Mathlib.Data.List.Nodup
import Mathlib.Combinatorics.SimpleGraph.Clique
import Order67RootCoverageGates
import Order67TenResidueGraphLabels

/-! A common clause encoding of the tight twelve-vertex ten-anchor residue. -/
namespace Erdos151.Order67.TenResidueFormula

open Finset SimpleGraph Std.Sat
open Sym2

def orderedPairs (n : Nat) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter fun p => decide (p.1 < p.2)

@[simp] theorem mem_orderedPairs {n : Nat} {i j : Fin n} :
    (i, j) ∈ orderedPairs n ↔ i < j := by
  simp [orderedPairs]

theorem orderedPairs_nodup (n : Nat) : (orderedPairs n).Nodup := by
  unfold orderedPairs
  exact List.Nodup.filter _ ((List.nodup_finRange n).product (List.nodup_finRange n))

def vertexId (i j : Fin 12) : Nat :=
  min i.val j.val * 12 + max i.val j.val + 1

theorem vertexId_le (i j : Fin 12) : vertexId i j ≤ 144 := by
  have hi : min i.val j.val < 12 := (Nat.min_le_left _ _).trans_lt i.isLt
  have hj : max i.val j.val < 12 := max_lt i.isLt j.isLt
  unfold vertexId
  omega

def edgeLiteral (i j : Fin 12) (sign : Bool := true) : Literal Nat := (vertexId i j, sign)

def adjacencyAssignment (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (var : Nat) : Bool :=
  decide (G.Adj (Fin.ofNat 12 ((var - 1) / 12)) (Fin.ofNat 12 ((var - 1) % 12)))

theorem adjacencyAssignment_id (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (i j : Fin 12) :
    adjacencyAssignment G (vertexId i j) = decide (G.Adj i j) := by
  wlog h : i ≤ j
  · have hOrdered : j ≤ i := by omega
    have hId : vertexId i j = vertexId j i := by simp [vertexId, min_comm, max_comm]
    rw [hId, this G j i hOrdered]
    simp only [G.adj_comm]
  have hv : i.val ≤ j.val := h
  unfold adjacencyAssignment vertexId
  rw [min_eq_left hv, max_eq_right hv]
  have hFirst : (Fin.ofNat 12 ((i.val * 12 + j.val + 1 - 1) / 12)) = i := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change ((i.val * 12 + j.val + 1 - 1) / 12) % 12 = i.val
    omega
  have hSecond : (Fin.ofNat 12 ((i.val * 12 + j.val + 1 - 1) % 12)) = j := by
    apply Fin.ext
    have hj := j.isLt
    change ((i.val * 12 + j.val + 1 - 1) % 12) % 12 = j.val
    omega
  rw [hFirst, hSecond]

@[simp] theorem edgeLiteral_pos (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (i j : Fin 12) :
    literalValue (adjacencyAssignment G) (edgeLiteral i j true) = decide (G.Adj i j) := by
  simp [literalValue, edgeLiteral, adjacencyAssignment_id]

@[simp] theorem edgeLiteral_neg (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (i j : Fin 12) :
    literalValue (adjacencyAssignment G) (edgeLiteral i j false) = decide (¬ G.Adj i j) := by
  simp [literalValue, edgeLiteral, adjacencyAssignment_id]

def edgeLiterals (sign : Bool) : List (Literal Nat) :=
  (orderedPairs 12).map fun p => edgeLiteral p.1 p.2 sign

private theorem graphEdgeFinset_eq_image (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    ((orderedPairs 12).toFinset.filter (fun p => G.Adj p.1 p.2)).image (fun p => s(p.1, p.2))
      = G.edgeFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, he⟩
      change G.Adj a b at hab
      change s(a, b) = s(i, j) at he
      rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ha ▸ hb ▸ hab
      · exact ha ▸ hb ▸ hab.symm
    · intro hij
      rcases lt_or_gt_of_ne hij.ne with h | h
      · exact ⟨(i, j), ⟨mem_orderedPairs.mpr h, hij⟩, rfl⟩
      · exact ⟨(j, i), ⟨mem_orderedPairs.mpr h, hij.symm⟩, Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩

private theorem graphEdge_count (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] :
    (edgeLiterals true).countP (literalValue (adjacencyAssignment G)) = G.edgeFinset.card := by
  classical
  let present := (orderedPairs 12).toFinset.filter (fun p => G.Adj p.1 p.2)
  have hInj : Set.InjOn (fun p : Fin 12 × Fin 12 => s(p.1, p.2)) present := by
    intro p hp q hq h
    rcases p with ⟨i, j⟩
    rcases q with ⟨u, v⟩
    have hij := mem_orderedPairs.mp (List.mem_toFinset.mp (mem_filter.mp hp).1)
    have huv := mem_orderedPairs.mp (List.mem_toFinset.mp (mem_filter.mp hq).1)
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (not_lt_of_ge huv.le hij).elim
  have hCount : present.card = (orderedPairs 12).countP (fun p => decide (G.Adj p.1 p.2)) :=
    (orderedPairs_nodup 12).card_eq_countP
  rw [edgeLiterals, List.countP_map, ← graphEdgeFinset_eq_image G, card_image_of_injOn hInj, hCount]
  simp [Function.comp_def]

abbrev VertexPair := Fin 12 × Fin 12
abbrev Four := VertexPair × VertexPair
abbrev EdgeTest := VertexPair × Bool

def fourTuples : List Four :=
  ((orderedPairs 12).product (orderedPairs 12)).filter fun q => decide (q.1.2 < q.2.1)

def fourPairs (q : Four) : List VertexPair :=
  let ((a, b), (c, d)) := q
  [(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)]

def fourVertices (q : Four) : Finset (Fin 12) := {q.1.1, q.1.2, q.2.1, q.2.2}

private theorem fourVertices_card {q : Four} (hq : q ∈ fourTuples) : (fourVertices q).card = 4 := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have h : (a < b ∧ c < d) ∧ b < c := by simpa [fourTuples] using hq
  obtain ⟨⟨hab, hcd⟩, hbc⟩ := h
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hab.trans hbd
  simp [fourVertices, hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne]

private theorem fourVertices_pairwise {R : Fin 12 → Fin 12 → Prop} (hSym : ∀ ⦃i j⦄, R i j → R j i)
    (q : Four) (h : ∀ p ∈ fourPairs q, R p.1 p.2) : (fourVertices q : Set (Fin 12)).Pairwise R := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hab := h (a, b) (by simp [fourPairs])
  have hac := h (a, c) (by simp [fourPairs])
  have had := h (a, d) (by simp [fourPairs])
  have hbc := h (b, c) (by simp [fourPairs])
  have hbd := h (b, d) (by simp [fourPairs])
  have hcd := h (c, d) (by simp [fourPairs])
  intro x hx y hy hne
  simp only [fourVertices, mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first | exact (hne rfl).elim | assumption | apply hSym; assumption

def ramseyTests (q : Four) (sign : Bool) : List EdgeTest :=
  (fourPairs q).map fun p => (p, sign)

def baseTests (base : Fin 6 → Fin 6 → Bool) : List (List EdgeTest) :=
  (orderedPairs 6).map fun p => [((residueAnchorIndex p.1, residueAnchorIndex p.2), base p.1 p.2)]

def pinTests (paths : Bool) : List (List EdgeTest) :=
  (residuePinPairs paths).flatMap fun p =>
    let u := residueAnchorIndex p.1
    let v := residueAnchorIndex p.2
    [((u, v), true)] :: (List.finRange 12).map (fun z => [((z, u), false), ((z, v), false)])

def plainTests (paths : Bool) (base : Fin 6 → Fin 6 → Bool) : List (List EdgeTest) :=
  fourTuples.flatMap (fun q => [ramseyTests q true, ramseyTests q false]) ++
    baseTests base ++ pinTests paths

def encodeTest (t : EdgeTest) : Literal Nat := edgeLiteral t.1.1 t.1.2 t.2

def plainFormula (paths : Bool) (base : Fin 6 → Fin 6 → Bool) : CNF Nat :=
  ⟨((plainTests paths base).map (List.map encodeTest)).toArray⟩

def requests : List SequentialRequest :=
  [⟨edgeLiterals true, 26, none⟩, ⟨edgeLiterals false, 40, none⟩]

def fixedBaseFormula (paths : Bool) (base : Fin 6 → Fin 6 → Bool) : CNF Nat :=
  plainAndSequential (plainFormula paths base) requests 144

private theorem ramseyTests_sat (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ S : Finset (Fin 12), G.IsIndepSet S → S.card ≤ 3)
    {q : Four} (hq : q ∈ fourTuples) (sign : Bool) :
    CNF.Clause.eval (adjacencyAssignment G) ((ramseyTests q sign).map encodeTest) = true := by
  have hCard := fourVertices_card hq
  cases sign
  · obtain ⟨p, hp, hMissing⟩ : ∃ p ∈ fourPairs q, ¬ G.Adj p.1 p.2 := by
      by_contra! hAll
      exact hClique (fourVertices q) ⟨fourVertices_pairwise (fun _ _ h => h.symm) q hAll, hCard⟩
    apply coverage_clause_sat_of_true (lit := encodeTest (p, false))
    · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    · simp [encodeTest, hMissing]
  · obtain ⟨p, hp, hEdge⟩ : ∃ p ∈ fourPairs q, G.Adj p.1 p.2 := by
      by_contra! hAll
      have hSym : ∀ ⦃i j⦄, ¬ G.Adj i j → ¬ G.Adj j i := fun _ _ h h' => h h'.symm
      have hSmall := hIndep (fourVertices q) (fourVertices_pairwise hSym q hAll)
      omega
    apply coverage_clause_sat_of_true (lit := encodeTest (p, true))
    · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    · simp [encodeTest, hEdge]

private theorem plainFormula_sat (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    {paths : Bool} {base : Fin 6 → Fin 6 → Bool} (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 12), G.IsIndepSet S → S.card ≤ 3)
    (hBase : ∀ i j, base i j = decide (G.Adj (residueAnchorIndex i) (residueAnchorIndex j)))
    (hPin : ∀ p ∈ residuePinPairs paths, Bare G (residueAnchorIndex p.1) (residueAnchorIndex p.2)) :
    (plainFormula paths base).Sat (adjacencyAssignment G) := by
  rw [CNF.Sat, CNF.eval, Array.all_eq_true_iff_forall_mem]
  intro c hc
  obtain ⟨tests, hTests, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hc)
  simp only [plainTests, List.mem_append] at hTests
  rcases hTests with (hTests | hTests) | hTests
  · obtain ⟨q, hq, hSign⟩ := List.mem_flatMap.mp hTests
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSign
    rcases hSign with rfl | rfl
    · exact ramseyTests_sat G hClique hIndep hq true
    · exact ramseyTests_sat G hClique hIndep hq false
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hTests
    have h := hBase p.1 p.2
    apply coverage_clause_sat_of_true
      (lit := encodeTest ((residueAnchorIndex p.1, residueAnchorIndex p.2), base p.1 p.2)) (by simp)
    cases hb : base p.1 p.2
    · have hn : ¬ G.Adj (residueAnchorIndex p.1) (residueAnchorIndex p.2) := by simpa [hb] using h.symm
      simp [encodeTest, hn]
    · have he : G.Adj (residueAnchorIndex p.1) (residueAnchorIndex p.2) := by simpa [hb] using h.symm
      simp [encodeTest, he]
  · obtain ⟨p, hp, hClause⟩ := List.mem_flatMap.mp hTests
    have hBare := hPin p hp
    rcases List.mem_cons.mp hClause with rfl | hZ
    · exact coverage_clause_sat_of_true
        (lit := encodeTest ((residueAnchorIndex p.1, residueAnchorIndex p.2), true))
        (by simp) (by simp [encodeTest, hBare.1])
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hZ
      by_cases hz : G.Adj z (residueAnchorIndex p.1)
      · have hnv : ¬ G.Adj z (residueAnchorIndex p.2) := fun hv => hBare.2 ⟨z, hz, hv⟩
        exact coverage_clause_sat_of_true (lit := encodeTest ((z, residueAnchorIndex p.2), false))
          (by simp) (by simp [encodeTest, hnv])
      · exact coverage_clause_sat_of_true (lit := encodeTest ((z, residueAnchorIndex p.1), false))
          (by simp) (by simp [encodeTest, hz])

private theorem edgeLiterals_primary (sign : Bool) {l : Literal Nat} (hl : l ∈ edgeLiterals sign) :
    l.1 ≤ 144 := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
  exact vertexId_le p.1 p.2

/-- Every counterexample with the specified induced base and bare pins gives
a satisfying assignment of the exact fixed-base DIMACS formula. -/
theorem fixedBaseFormula_sat (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    {paths : Bool} {base : Fin 6 → Fin 6 → Bool} (hClique : G.CliqueFree 4)
    (hIndep : ∀ S : Finset (Fin 12), G.IsIndepSet S → S.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26)
    (hBase : ∀ i j, base i j = decide (G.Adj (residueAnchorIndex i) (residueAnchorIndex j)))
    (hPin : ∀ p ∈ residuePinPairs paths, Bare G (residueAnchorIndex p.1) (residueAnchorIndex p.2)) :
    ∃ assignment, (fixedBaseFormula paths base).Sat assignment := by
  have hNeg : (edgeLiterals true).map coverageNeg = edgeLiterals false := by
    simp [edgeLiterals, coverageNeg, edgeLiteral, List.map_map, Function.comp_def]
  have hLen : (edgeLiterals true).length = 66 := by decide +kernel
  have hPos := (graphEdge_count G).trans hEdges
  have hComplement := coverage_count_add_neg (adjacencyAssignment G) (edgeLiterals true)
  rw [hNeg, hLen, hPos] at hComplement
  obtain ⟨extended, _, hSat⟩ := plainAndSequential_sat (plainFormula paths base) requests
    144 144 (adjacencyAssignment G) le_rfl (plainFormula_sat G hClique hIndep hBase hPin)
    (by
      intro c hc l hl
      obtain ⟨tests, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hc)
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
      exact vertexId_le t.1.1 t.1.2)
    (by
      intro req hReq
      simp only [requests, List.mem_cons, List.not_mem_nil, or_false] at hReq
      rcases hReq with rfl | rfl
      · exact ⟨fun _ hl => edgeLiterals_primary true hl, by simp⟩
      · exact ⟨fun _ hl => edgeLiterals_primary false hl, by simp⟩)
    (by
      intro req hReq
      simp only [requests, List.mem_cons, List.not_mem_nil, or_false] at hReq
      rcases hReq with rfl | rfl
      · exact ⟨by simp, fun _ => hPos.le⟩
      · refine ⟨by simp, fun _ => ?_⟩
        change (edgeLiterals false).countP (literalValue (adjacencyAssignment G)) ≤ 40
        omega)
  exact ⟨extended, hSat⟩

end Erdos151.Order67.TenResidueFormula
