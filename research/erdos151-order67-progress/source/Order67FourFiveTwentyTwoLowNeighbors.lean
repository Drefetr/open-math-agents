import Order67FourFiveRootWidthDensity

/-! The low neighbors of a single degree-seven vertex cannot form a cubic link at order 22. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem four_five_twenty_two_no_cubic_low_neighbors {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {y : Fin 22} (hy : G.degree y = 7)
    (D : Finset (Fin 22)) (hDN : D ⊆ G.neighborFinset y) (hD : D.Nonempty)
    (hDegree : ∀ x ∈ D, G.degree x = 6) (hInside : ∀ x ∈ D, (D.filter (G.Adj x)).card = 3) : False := by
  let R := insert y D
  let S := univ \ R
  have hyD : y ∉ D := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (hDN h))
  have hDMax := card_le_card hDN
  rw [G.card_neighborFinset_eq_degree, hy] at hDMax
  obtain ⟨x, hx⟩ := hD
  let P := D.filter (G.Adj x)
  have hP : P.card = 3 := hInside x hx
  have hPI : G.IsIndepSet P := by
    intro u hu v hv hne huv
    obtain ⟨huD, hxu⟩ := mem_filter.mp hu
    obtain ⟨hvD, hxv⟩ := mem_filter.mp hv
    have hyx := (G.mem_neighborFinset y x).mp (hDN hx)
    have hyu := (G.mem_neighborFinset y u).mp (hDN huD)
    have hyv := (G.mem_neighborFinset y v).mp (hDN hvD)
    exact residual_neighbor_triple_triangle_free hG hyx hyu hyv ⟨hxu, hxv, huv⟩
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < P.card by omega)
  have hzD : z ∈ D := (mem_filter.mp hz).1
  let T := D.filter (G.Adj z)
  have hT : T.card = 3 := hInside z hzD
  have hPT : Disjoint P T := Finset.disjoint_left.mpr fun w hwP hwT =>
    have hzw := (mem_filter.mp hwT).2
    hPI hz hwP hzw.ne hzw
  have hDMin := card_le_card (show P ∪ T ⊆ D from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hPT, hP, hT] at hDMin
  have hEven : 3 * D.card = 2 * (G.induce (D : Set (Fin 22))).edgeFinset.card := by
    rw [← residue_internal_degree_sum, sum_congr rfl hInside, sum_const, smul_eq_mul, Nat.mul_comm]
  have hDCard : D.card = 6 := by omega
  have hR : R.card = 7 := by rw [show R = insert y D from rfl, card_insert_of_notMem hyD, hDCard]
  have hS : S.card = 15 := by
    change (univ \ R).card = 15
    rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR]
  have hRS : Disjoint R S := Finset.disjoint_left.mpr fun _ hr hs => (mem_sdiff.mp hs).2 hr
  have hUnion : R ∪ S = univ := union_sdiff_of_subset (subset_univ R)
  have hCross (a : Fin 22) (ha : a ∈ P) : (S.filter (G.Adj a)).card = 2 := by
    have haD : a ∈ D := (mem_filter.mp ha).1
    have hay := ((G.mem_neighborFinset y a).mp (hDN haD)).symm
    have hIn : (R.filter (G.Adj a)).card = 4 := by
      rw [show R = insert y D from rfl, filter_insert, if_pos hay,
        card_insert_of_notMem (fun hy => hyD (mem_filter.mp hy).1), hInside a haD]
    have hN : G.neighborFinset a = (univ : Finset (Fin 22)).filter (G.Adj a) := by
      ext b
      simp [G.mem_neighborFinset]
    have hTotal := G.card_neighborFinset_eq_degree a
    rw [hN, ← hUnion, filter_union, card_union_of_disjoint (hRS.mono (filter_subset _ _) (filter_subset _ _)),
      hIn, hDegree a haD] at hTotal
    omega
  have hCut := four_five_independent_cut_width hG (R := univ)
    (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ P) (subset_univ S)
    (hRS.mono_left ((filter_subset _ _ : P ⊆ D).trans (subset_insert _ _))) hPI (by omega) (by omega)
  rw [hS, hP, show fourFiveCommonMissCap 3 = 3 by rfl, sum_congr rfl hCross, sum_const, smul_eq_mul, hP] at hCut
  omega

end Erdos151.Order67
