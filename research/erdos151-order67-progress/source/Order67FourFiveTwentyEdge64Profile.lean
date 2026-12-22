import Order67FourFiveRootWidthDensity
import Order67FourFiveWidthVectors

/-! A degree-six link in the 64-edge case has at most two degree-seven
vertices. When it has two, they are adjacent and one has two degree-six
neighbors inside the link. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The neighbors of `x` of exactly degree `d`. -/
def twentyDegreeNeighbors (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (d : Nat) (x : Fin 20) : Finset (Fin 20) :=
  univ.filter fun y => G.degree y = d ∧ G.Adj x y

@[simp] theorem mem_twentyDegreeNeighbors {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    {d : Nat} {x y : Fin 20} : y ∈ twentyDegreeNeighbors G d x ↔ G.degree y = d ∧ G.Adj x y := by
  simp [twentyDegreeNeighbors]

private def twentyWidthDegree (rows : Array Nat) (w : Fin 6 → Nat) (j : Fin 6) : Nat :=
  1 + residualRootNeighborDegree 6 rows j.val + w j

private def twentyWidthHigh (rows : Array Nat) (w : Fin 6 → Nat) : Finset (Fin 6) :=
  univ.filter fun j => twentyWidthDegree rows w j = 7

private def twentyWidthLowAt (rows : Array Nat) (w : Fin 6 → Nat) (a : Fin 6) : Finset (Fin 6) :=
  univ.filter fun j => twentyWidthDegree rows w j = 6 ∧ residualRootAdj rows a.val j.val = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem twenty_edge64_width_profile_check : ∀ i : Fin 38,
    let rows := atlasLevel6Rows[i.val]?.getD #[]
    let budget := fourFiveRootWidthBudget 6 33 64 rows
    (fourFiveWidthVectors 13 6 budget rows).all (fun w =>
      let H := twentyWidthHigh rows w
      decide ((∀ j, twentyWidthDegree rows w j ≤ 7) → H.card ≤ 2 ∧
        (H.card = 2 →
          (∀ a ∈ H, ∀ b ∈ H, a ≠ b → residualRootAdj rows a.val b.val = true) ∧
          ∃ a ∈ H, (twentyWidthLowAt rows w a).card = 2))) = true := by
  decide +kernel

open Classical in
/-- Project the checked two-high link profile to the physical graph. -/
theorem twenty_edge64_degree_six_high_profile {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 64)
    (hMin : ∀ x, 6 ≤ G.degree x) (hMax : ∀ x, G.degree x ≤ 7)
    {v : Fin 20} (hv : G.degree v = 6) :
    let H := twentyDegreeNeighbors G 7 v
    let L := twentyDegreeNeighbors G 6 v
    H.card ≤ 2 ∧ (H.card = 2 →
      (∀ a ∈ H, ∀ b ∈ H, a ≠ b → G.Adj a b) ∧
      ∃ a ∈ H, (L.filter (G.Adj a)).card = 2) := by
  let H := twentyDegreeNeighbors G 7 v
  let L := twentyDegreeNeighbors G 6 v
  have hSide : (Gᶜ.neighborFinset v).card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide
    (fun _ _ => residual_thirteen_edges_ge_33)
  obtain ⟨i, e, w, hN, _, hDegree, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFloor hEdges atlasLevel6Rows atlasEightCover6
  let rows := atlasLevel6Rows[i.val]?.getD #[]
  let H' := twentyWidthHigh rows w
  have hUpper (j : Fin 6) : twentyWidthDegree rows w j ≤ 7 := by
    change 1 + residualRootNeighborDegree 6 rows j.val + w j ≤ 7
    exact (hDegree j).symm ▸ hMax (e j)
  have hRel (j k : Fin 6) : G.Adj (e j) (e k) ↔ residualRootAdj rows j.val k.val = true :=
    (hAdj j k).trans (residualRootAdj_iff rows j k).symm
  have hProjected := of_decide_eq_true (List.all_eq_true.mp (twenty_edge64_width_profile_check i) w
    (four_five_width_vectors_complete hModel)) hUpper
  change H'.card ≤ 2 ∧ (H'.card = 2 →
    (∀ a ∈ H', ∀ b ∈ H', a ≠ b → residualRootAdj rows a.val b.val = true) ∧
    ∃ a ∈ H', (twentyWidthLowAt rows w a).card = 2) at hProjected
  have hIn (j : Fin 6) : G.Adj v (e j) :=
    (G.mem_neighborFinset _ _).mp (hN ▸ mem_map.mpr ⟨j, mem_univ _, rfl⟩)
  have hFrom {y : Fin 20} (hy : G.Adj v y) : ∃ j, e j = y := by
    obtain ⟨j, _, hj⟩ := mem_map.mp (hN.symm ▸ (G.mem_neighborFinset _ _).mpr hy)
    exact ⟨j, hj⟩
  have hMapHigh : H'.map e = H := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact mem_twentyDegreeNeighbors.mpr ⟨(hDegree j).trans (mem_filter.mp hj).2, hIn j⟩
    · intro hy
      obtain ⟨hyD, hyN⟩ := mem_twentyDegreeNeighbors.mp hy
      obtain ⟨j, rfl⟩ := hFrom hyN
      exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (hDegree j).symm.trans hyD⟩, rfl⟩
  have hCardHigh : H.card = H'.card := hMapHigh ▸ card_map e
  change H.card ≤ 2 ∧ (H.card = 2 →
    (∀ a ∈ H, ∀ b ∈ H, a ≠ b → G.Adj a b) ∧ ∃ a ∈ H, (L.filter (G.Adj a)).card = 2)
  refine ⟨hCardHigh.trans_le hProjected.1, fun hTwo => ?_⟩
  obtain ⟨hEdge, a, ha, hSize⟩ := hProjected.2 (hCardHigh.symm.trans hTwo)
  refine ⟨?_, e a, hMapHigh ▸ mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
  · intro x hx y hy hne
    obtain ⟨j, hj, rfl⟩ := mem_map.mp (hMapHigh.symm ▸ hx)
    obtain ⟨k, hk, rfl⟩ := mem_map.mp (hMapHigh.symm ▸ hy)
    exact (hRel j k).2 (hEdge j hj k hk (fun h => hne (congrArg e h)))
  · have hMapLow : (twentyWidthLowAt rows w a).map e = L.filter (G.Adj (e a)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
        obtain ⟨hjDeg, hjAdj⟩ := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_twentyDegreeNeighbors.mpr ⟨(hDegree j).trans hjDeg, hIn j⟩,
          (hRel a j).2 hjAdj⟩
      · intro hy
        obtain ⟨hyL, hyAdj⟩ := mem_filter.mp hy
        obtain ⟨hyD, hyN⟩ := mem_twentyDegreeNeighbors.mp hyL
        obtain ⟨j, rfl⟩ := hFrom hyN
        exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (hDegree j).symm.trans hyD,
          (hRel a j).1 hyAdj⟩, rfl⟩
    rw [← hMapLow, card_map, hSize]

end Erdos151.Order67
