import Order67RootedCutPackedTables
import Order67ResidualRootTriplePhysical

/-! A physical `(4,5)` cut satisfies the packed row and pair conditions. -/

namespace Erdos151.Order67

open Finset SimpleGraph

noncomputable def rootedCutPhysicalMasks {n s d : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) (i : Nat) : Nat :=
  rootMaskCode (residualRootLabeledSelection G eS eN i)

open Classical in
theorem rooted_cut_packed_physical_row {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (far : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hFar : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows far).Adj a b) (i : Fin d) :
    (rootedCutPackedTables s far).row.testBit (rootedCutPhysicalMasks G eS eN i.val) = true := by
  let m := rootedCutPhysicalMasks G eS eN i.val
  have hm : m < 2 ^ s := rootMaskCode_bound _
  change (rootedCutPackedTables s far).row.testBit m = true
  rw [rooted_cut_packed_row_at far hm]
  apply List.all_eq_true.mpr
  rintro ⟨a, b, c⟩ habc
  obtain ⟨hlist, hadj⟩ := List.mem_filter.mp habc
  obtain ⟨ha, hb, hc, _, _⟩ := (residual_root_triples_membership s a b c).mp hlist
  let A : Fin s := ⟨a, ha⟩
  let B : Fin s := ⟨b, hb⟩
  let C : Fin s := ⟨c, hc⟩
  have hx {j : Fin s} (h : m.testBit j.val = true) : G.Adj (eN i) (eS j) :=
    (residual_root_labeled_cross_bit eS eN i j).mp h
  have hf {j k : Fin s} (h : residualRootAdj far j.val k.val = true) : G.Adj (eS j) (eS k) :=
    (hFar j k).mpr ((residualRootAdj_iff far j k).mp h)
  simp only [Bool.and_eq_true] at hadj
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true] at h
  exact residual_neighbor_triple_triangle_free hG
    (hx (j := A) h.1.1) (hx (j := B) h.1.2) (hx (j := C) h.2)
    ⟨hf (j := A) (k := B) hadj.1.1, hf (j := A) (k := C) hadj.1.2,
      hf (j := B) (k := C) hadj.2⟩

open Classical in
private theorem rooted_cut_packed_physical_common {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (far : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hFar : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows far).Adj a b)
    {i j : Fin d} (hij : G.Adj (eN i) (eN j)) :
    (rootedCutPackedTables s far).common.testBit
      (rootedCutPhysicalMasks G eS eN i.val &&& rootedCutPhysicalMasks G eS eN j.val) = true := by
  let m := rootedCutPhysicalMasks G eS eN
  have hj : m j.val < 2 ^ s := rootMaskCode_bound _
  change (rootedCutPackedTables s far).common.testBit (m i.val &&& m j.val) = true
  rw [rooted_cut_packed_common_at far (Nat.and_lt_two_pow _ hj)]
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ hab
  obtain ⟨hlist, hadj⟩ := List.mem_filter.mp hab
  obtain ⟨ha, hb, _⟩ := (residual_root_pairs_membership s a b).mp hlist
  let A : Fin s := ⟨a, ha⟩
  let B : Fin s := ⟨b, hb⟩
  have hFarAB : G.Adj (eS A) (eS B) := (hFar A B).mpr ((residualRootAdj_iff far A B).mp hadj)
  have hx {k : Fin d} {l : Fin s} (h : (m k.val).testBit l.val = true) : G.Adj (eN k) (eS l) :=
    (residual_root_labeled_cross_bit eS eN k l).mp h
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact residual_neighbor_triple_triangle_free hG hij
    (hx (k := i) (l := A) h.1.1) (hx (k := i) (l := B) h.2.1)
    ⟨hx (k := j) (l := A) h.1.2, hx (k := j) (l := B) h.2.2, hFarAB⟩

open Classical in
private theorem rooted_cut_packed_physical_touching {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hGc : Gᶜ.CliqueFree 5) (far : Array Nat)
    (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hSeparate : ∀ i j, eS j ≠ eN i)
    (hFar : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows far).Adj a b)
    {i j : Fin d} (hne : i ≠ j) (hij : ¬ G.Adj (eN i) (eN j)) :
    (rootedCutPackedTables s far).touching.testBit
      (rootedCutPhysicalMasks G eS eN i.val ||| rootedCutPhysicalMasks G eS eN j.val) = true := by
  let m := rootedCutPhysicalMasks G eS eN
  have hi : m i.val < 2 ^ s := rootMaskCode_bound _
  have hj : m j.val < 2 ^ s := rootMaskCode_bound _
  change (rootedCutPackedTables s far).touching.testBit (m i.val ||| m j.val) = true
  rw [rooted_cut_packed_touching_at far (Nat.or_lt_two_pow hi hj)]
  apply List.all_eq_true.mpr
  rintro ⟨a, b, c⟩ habc
  obtain ⟨hlist, hnot⟩ := List.mem_filter.mp habc
  obtain ⟨ha, hb, hc, hab, hbc⟩ := (residual_root_triples_membership s a b c).mp hlist
  let A : Fin s := ⟨a, ha⟩
  let B : Fin s := ⟨b, hb⟩
  let C : Fin s := ⟨c, hc⟩
  have hf {k l : Fin s} (hne : k.val < l.val) (h : residualRootAdj far k.val l.val = false) :
      Gᶜ.Adj (eS k) (eS l) := by
    refine (G.compl_adj _ _).mpr ⟨eS.injective.ne (ne_of_lt (show k < l from hne)), ?_⟩
    intro hadj
    have hv := (residualRootAdj_iff far k l).mpr ((hFar k l).mp hadj)
    rw [h] at hv
    contradiction
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnot
  have hTri : Gᶜ.IsNClique 3 ({eS A, eS B, eS C} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨eS A, eS B, eS C, hf (k := A) (l := B) hab hnot.1.1,
      hf (k := A) (l := C) (hab.trans hbc) hnot.1.2, hf (k := B) (l := C) hbc hnot.2, rfl⟩
  simp only [Nat.testBit_or]
  by_contra h
  have hnone := Bool.eq_false_iff.mpr h
  simp only [Bool.or_eq_false_iff] at hnone
  have hmiss {k : Fin d} {l : Fin s} (hb : (m k.val).testBit l.val = false) : Gᶜ.Adj (eN k) (eS l) :=
    (G.compl_adj _ _).mpr ⟨(hSeparate k l).symm,
      fun h => (Bool.eq_false_iff.mp hb) ((residual_root_labeled_cross_bit eS eN k l).mpr h)⟩
  have hQ := hTri.insert (a := eN i) (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hmiss (k := i) (l := A) hnone.1.1.1
    · exact hmiss (k := i) (l := B) hnone.1.2.1
    · exact hmiss (k := i) (l := C) hnone.2.1)
  apply hGc _ (hQ.insert (a := eN j) ?_)
  intro u hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ((G.compl_adj _ _).mpr ⟨eN.injective.ne hne, hij⟩).symm
  · exact hmiss (k := j) (l := A) hnone.1.1.2
  · exact hmiss (k := j) (l := B) hnone.1.2.2
  · exact hmiss (k := j) (l := C) hnone.2.2

open Classical in
theorem rooted_cut_packed_physical_pair_of_separate {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (near far : Array Nat) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hSeparate : ∀ i j, eS j ≠ eN i)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFar : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows far).Adj a b)
    {i j : Fin d} (hne : i ≠ j) :
    rootedCutPackedPair near (rootedCutPackedTables s far) i.val j.val
      (rootedCutPhysicalMasks G eS eN i.val) (rootedCutPhysicalMasks G eS eN j.val) = true := by
  unfold rootedCutPackedPair
  split
  · rename_i h
    exact rooted_cut_packed_physical_common hG far eS eN hFar ((hNear i j).mpr ((residualRootAdj_iff near i j).mp h))
  · rename_i h
    exact rooted_cut_packed_physical_touching hGc far eS eN hSeparate hFar hne
      (fun hadj => h ((residualRootAdj_iff near i j).mpr ((hNear i j).mp hadj)))

open Classical in
theorem rooted_cut_pair_search_of_separate {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    {near far : Array Nat} {eS : Fin s ↪ Fin n} {eN : Fin d ↪ Fin n}
    (hSeparate : ∀ i j, eS j ≠ eN i)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFar : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows far).Adj a b)
    {widths selected : List Nat} (hDistinct : selected.Nodup) (hIndices : ∀ i ∈ selected, i < d)
    (hWidths : ∀ i : Fin d, (residualRootLabeledSelection G eS eN i.val).card = widths[i.val]?.getD 0)
    {accept : (Nat → Nat) → Bool}
    (hAccept : ∀ result, (∀ i ∈ selected, result i = rootedCutPhysicalMasks G eS eN i) → accept result = true) :
    rootedCutPairSearch s near far widths selected accept = true := by
  unfold rootedCutPairSearch
  apply residual_root_selected_rows_search_complete (rootedCutPhysicalMasks G eS eN) hDistinct
  · intro i hi
    let j : Fin d := ⟨i, hIndices i hi⟩
    have hBound : rootedCutPhysicalMasks G eS eN i < 2 ^ s := rootMaskCode_bound _
    have hCard : residualRootMaskCard s (rootedCutPhysicalMasks G eS eN i) = widths[i]?.getD 0 := by
      change residualRootMaskCard s (rootMaskCode (residualRootLabeledSelection G eS eN j.val)) = _
      rw [residual_root_mask_code_card]
      exact hWidths j
    have hWithin : widths[i]?.getD 0 ≤ s := hCard ▸ residual_root_mask_card_le_size s _
    exact rooted_cut_packed_options_mem (rooted_cut_mask_options_mem hBound hWithin hCard)
      (rooted_cut_packed_physical_row hG far eS eN hFar j)
  · intro i hi j hj hne
    exact rooted_cut_packed_physical_pair_of_separate hG hGc near far eS eN hSeparate hNear hFar
      (i := ⟨i, hIndices i hi⟩) (j := ⟨j, hIndices j hj⟩) (fun h => hne (congrArg Fin.val h))
  · exact hAccept

open Classical in
theorem rooted_cut_packed_physical_pair {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {v : Fin n}
    (near far : Array Nat) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    {i j : Fin d} (hne : i ≠ j) :
    rootedCutPackedPair near (rootedCutPackedTables s far) i.val j.val
      (rootedCutPhysicalMasks G eS eN i.val) (rootedCutPhysicalMasks G eS eN j.val) = true :=
  rooted_cut_packed_physical_pair_of_separate hG hGc near far eS eN
    (residual_root_labeled_side_separation hS hN) hNear hFar hne

open Classical in
theorem rooted_cut_pair_search_physical {n s d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {v : Fin n}
    {near far : Array Nat} {eS : Fin s ↪ Fin n} {eN : Fin d ↪ Fin n}
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    {widths selected : List Nat} (hDistinct : selected.Nodup) (hIndices : ∀ i ∈ selected, i < d)
    (hWidths : ∀ i : Fin d, ((Gᶜ.neighborFinset v).filter (G.Adj (eN i))).card = widths[i.val]?.getD 0)
    {accept : (Nat → Nat) → Bool}
    (hAccept : ∀ result, (∀ i ∈ selected, result i = rootedCutPhysicalMasks G eS eN i) → accept result = true) :
    rootedCutPairSearch s near far widths selected accept = true := by
  apply rooted_cut_pair_search_of_separate hG hGc (residual_root_labeled_side_separation hS hN)
    hNear hFar hDistinct hIndices _ hAccept
  intro i
  have hw := hWidths i
  rw [residual_labeled_filter_card eS _ hS] at hw
  simpa [residualRootLabeledSelection, i.isLt] using hw

end Erdos151.Order67
