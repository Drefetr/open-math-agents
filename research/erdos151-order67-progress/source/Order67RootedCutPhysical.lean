import Order67RootedCutCNF
import Order67ResidualDensityTwelveFourRootLabeling
import Order67ResidualRootTriplePhysical

/-! A physical rooted cut supplies the variables of its crossing formula. -/
namespace Erdos151.Order67

open Finset SimpleGraph Std.Tactic.BVDecide.LRAT

private def cutLabel {n d s : Nat} (v : Fin n) (eN : Fin d ↪ Fin n) (eS : Fin s ↪ Fin n)
    (i : Fin (1 + d + s)) : Fin n :=
  if h0 : i.val = 0 then v
  else if hN : i.val ≤ d then eN ⟨i.val - 1, by omega⟩
  else eS ⟨i.val - (d + 1), by have hi := i.isLt; omega⟩

private theorem cut_label_injective {n d s : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v : Fin n} {eN : Fin d ↪ Fin n} {eS : Fin s ↪ Fin n}
    (hN : univ.map eN = G.neighborFinset v) (hS : univ.map eS = Gᶜ.neighborFinset v)
    (hNear : ∀ i, G.Adj v (eN i)) (hFar : ∀ j, v ≠ eS j) : Function.Injective (cutLabel v eN eS) := by
  intro i j heq
  apply Fin.ext
  unfold cutLabel at heq
  repeat' split at heq
  · omega
  · exact ((hNear _).ne heq).elim
  · exact (hFar _ heq).elim
  · exact ((hNear _).ne heq.symm).elim
  · have h := congrArg Fin.val (eN.injective heq)
    dsimp at h
    omega
  · exact (residual_root_labeled_side_separation hS hN _ _ heq.symm).elim
  · exact (hFar _ heq.symm).elim
  · exact (residual_root_labeled_side_separation hS hN _ _ heq).elim
  · have h := congrArg Fin.val (eS.injective heq)
    dsimp at h
    omega

private def cutAssignment {n d s : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (eN : Fin d ↪ Fin n) (eS : Fin s ↪ Fin n) (k : Nat) : Bool :=
  if hi : (k - 1) / s < d then
    if hj : (k - 1) % s < s then decide (G.Adj (eN ⟨(k - 1) / s, hi⟩) (eS ⟨(k - 1) % s, hj⟩))
    else false
  else false

private theorem cut_assignment_entry {n d s : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (eN : Fin d ↪ Fin n) (eS : Fin s ↪ Fin n) (i : Fin d) (j : Fin s) :
    cutAssignment G eN eS (rootedCutVariable s i.val j.val) = decide (G.Adj (eN i) (eS j)) := by
  have hs : 0 < s := Nat.zero_lt_of_lt j.isLt
  have h : rootedCutVariable s i.val j.val - 1 = s * i.val + j.val := by
    unfold rootedCutVariable
    rw [Nat.mul_comm i.val s]
    omega
  simp only [cutAssignment, h, Nat.mul_add_div hs, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, dif_pos i.isLt, dif_pos j.isLt, Fin.eta]

open Classical in
theorem no_physical_rooted_cut_of_unsat {n d s minDegree : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (v : Fin n) {eN : Fin d ↪ Fin n} {eS : Fin s ↪ Fin n}
    (hN : univ.map eN = G.neighborFinset v) (hS : univ.map eS = Gᶜ.neighborFinset v)
    {near far : Array Nat} {widths : List Nat} {patterns : List (Bool × Finset (Fin (1 + d + s)))}
    (hNearRows : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFarRows : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    (hWidths : ∀ i : Fin d, ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card = widths[i.val]?.getD 0)
    (hMin : ∀ j : Fin s, minDegree ≤ G.degree (eS j))
    (hUnsat : (zeroIndexed (rootedCutFormula (d := d) (s := s) near far widths minDegree patterns)).Unsat) :
    False := by
  have hNear (i : Fin d) : G.Adj v (eN i) := by
    apply (G.mem_neighborFinset _ _).mp
    rw [← hN]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hFar (j : Fin s) : v ≠ eS j ∧ ¬ G.Adj v (eS j) := by
    apply (G.compl_adj _ _).mp
    apply (Gᶜ.mem_neighborFinset _ _).mp
    rw [← hS]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  let e : Fin (1 + d + s) ↪ Fin n := ⟨cutLabel v eN eS, cut_label_injective hN hS hNear (fun j => (hFar j).1)⟩
  let H := G.comap e
  have hHG : H.CliqueFree 4 := hG.comap (Embedding.comap e G).isContained
  have hHGc : Hᶜ.CliqueFree 5 := hGc.comap (Embedding.complEquiv (Embedding.comap e G)).isContained
  let a := cutAssignment G eN eS
  have hFit (i j : Fin (1 + d + s)) (hij : i < j) :
      H.Adj i j ↔ (rootedCutEdge (d := d) (s := s) near far i j).value a = true := by
    have hij' : i.val < j.val := hij
    have hj0 : j.val ≠ 0 := by omega
    change G.Adj (cutLabel v eN eS i) (cutLabel v eN eS j) ↔ _
    unfold rootedCutEdge
    by_cases hi0 : i.val = 0
    · by_cases hjd : j.val ≤ d
      · simpa [hi0, hj0, hjd, cutLabel, ProjectedGraphEdge.value] using hNear (⟨j.val - 1, by omega⟩ : Fin d)
      · simpa [hi0, hj0, hjd, cutLabel, ProjectedGraphEdge.value] using
          (hFar (⟨j.val - (d + 1), by have := j.isLt; omega⟩ : Fin s)).2
    by_cases hjd : j.val ≤ d
    · have hid : i.val ≤ d := by omega
      let ii : Fin d := ⟨i.val - 1, by omega⟩
      let jj : Fin d := ⟨j.val - 1, by omega⟩
      simp only [if_neg hi0, if_pos hjd, cutLabel, dif_neg hi0, dif_neg hj0, dif_pos hid, dif_pos hjd,
        ProjectedGraphEdge.value]
      exact (hNearRows ii jj).trans (residualRootAdj_iff near ii jj).symm
    · by_cases hid : d < i.val
      · have hid' : ¬ i.val ≤ d := by omega
        let ii : Fin s := ⟨i.val - (d + 1), by have := i.isLt; omega⟩
        let jj : Fin s := ⟨j.val - (d + 1), by have := j.isLt; omega⟩
        simp only [if_neg hi0, if_neg hjd, if_pos hid, cutLabel, dif_neg hi0, dif_neg hj0, dif_neg hid', dif_neg hjd,
          ProjectedGraphEdge.value]
        exact (hFarRows ii jj).trans (residualRootAdj_iff far ii jj).symm
      · have hid' : i.val ≤ d := by omega
        let ii : Fin d := ⟨i.val - 1, by omega⟩
        let jj : Fin s := ⟨j.val - (d + 1), by have := j.isLt; omega⟩
        simp only [if_neg hi0, if_neg hjd, if_neg hid, cutLabel, dif_neg hi0, dif_neg hj0, dif_neg hjd, dif_pos hid',
          ProjectedGraphEdge.value]
        change G.Adj (eN ii) (eS jj) ↔ cutAssignment G eN eS (rootedCutVariable s ii.val jj.val) = true
        rw [cut_assignment_entry, decide_eq_true_eq]
  have hRow (i : Nat) (hi : i < d) : (rootedCutRow s i).countP a = widths[i]?.getD 0 := by
    let ii : Fin d := ⟨i, hi⟩
    rw [rootedCutRow, List.countP_map, List.countP_eq_length_filter, residual_range_filter_card,
      ← hWidths ii, residual_labeled_filter_card eS _ hS]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    change cutAssignment G eN eS (rootedCutVariable s ii.val j.val) = true ↔ G.Adj (eN ii) (eS j)
    rw [cut_assignment_entry, decide_eq_true_eq]
  have hCol (j : Nat) (hj : j < s) :
      minDegree ≤ residualRootNeighborDegree s far j + (rootedCutColumn d s j).countP a := by
    let jj : Fin s := ⟨j, hj⟩
    have hExt : ((Gᶜ.neighborFinset v).filter (G.Adj (eS jj))).card = residualRootNeighborDegree s far j := by
      rw [residual_labeled_filter_card eS _ hS, ← show jj.val = j from rfl, residual_root_neighbor_degree_count,
        ← (atlasGraphOfRows far).card_neighborFinset_eq_degree]
      congr 1
      ext k
      simpa only [mem_filter, mem_univ, true_and, mem_neighborFinset] using hFarRows jj k
    have hCross : (rootedCutColumn d s j).countP a = (G.neighborFinset v |>.filter (G.Adj (eS jj))).card := by
      rw [rootedCutColumn, List.countP_map, List.countP_eq_length_filter, residual_range_filter_card,
        residual_labeled_filter_card eN _ hN]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
      change cutAssignment G eN eS (rootedCutVariable s i.val jj.val) = true ↔ G.Adj (eS jj) (eN i)
      rw [cut_assignment_entry, decide_eq_true_eq, G.adj_comm]
    rw [← hExt, hCross, Nat.add_comm, ← residual_root_nonneighbor_degree G v (eS jj) (hFar jj).2]
    exact hMin jj
  exact no_rooted_cut_of_unsat hHG hHGc a hFit hRow hCol hUnsat

open Classical in
theorem no_physical_rooted_cut_with_checked_refutation {n d s minDegree : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (v : Fin n) {eN : Fin d ↪ Fin n} {eS : Fin s ↪ Fin n}
    (hN : univ.map eN = G.neighborFinset v) (hS : univ.map eS = Gᶜ.neighborFinset v)
    {near far : Array Nat} {widths : List Nat} {patterns : List (Bool × Finset (Fin (1 + d + s)))}
    (hNearRows : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFarRows : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    (hWidths : ∀ i : Fin d, ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card = widths[i.val]?.getD 0)
    (hMin : ∀ j : Fin s, minDegree ≤ G.degree (eS j)) (trace : Array IntAction)
    (hTrace : check trace (zeroIndexed (rootedCutFormula (d := d) (s := s) near far widths minDegree patterns))) :
    False :=
  no_physical_rooted_cut_of_unsat hG hGc v hN hS hNearRows hFarRows hWidths hMin (check_sound trace _ hTrace)

end Erdos151.Order67
