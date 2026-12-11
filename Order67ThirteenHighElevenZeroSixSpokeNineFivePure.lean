import Order67ThirteenHighElevenZeroSixSpokeNineExtras
import Order67ThirteenHighElevenZeroSixSpokeNinePure

/-! An impure grade-nine high and its extras cannot fit into thirteen highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem pure_nine_five_of_nine_six_purity_and_extra_grades
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hH : H.card = 13) (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hPure : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x = 6 → PureAt G x)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu5 : spokes G H u = 5)
    (hExtra : ∀ v, G.Adj u v → ¬ Bare G u v → v ∈ H ∧ bareDegree G v = 9) :
    PureAt G u := by
  intro v huv
  by_contra hvB
  have hTri : ∃ w, G.Adj w u ∧ G.Adj w v := by
    by_contra h
    exact hvB ⟨huv,h⟩
  obtain ⟨w,hwu,hwv⟩ := hTri
  have hwB : ¬ Bare G u w := fun h => h.2 ⟨v,huv.symm,hwv.symm⟩
  obtain ⟨hvH,hv9⟩ := hExtra v huv hvB
  obtain ⟨hwH,hw9⟩ := hExtra w hwu.symm hwB
  have hv5 : spokes G H v ≤ 5 := by
    have h := hSp v hvH
    by_contra! hn
    have hp := hPure v hvH hv9 (by omega) u huv.symm
    exact hvB ⟨hp.1.symm,fun ⟨z,hzu,hzv⟩ => hp.2 ⟨z,hzv,hzu⟩⟩
  have hw5 : spokes G H w ≤ 5 := by
    have h := hSp w hwH
    by_contra! hn
    have hp := hPure w hwH hw9 (by omega) u hwu
    exact hwB ⟨hp.1.symm,fun ⟨z,hzu,hzw⟩ => hp.2 ⟨z,hzw,hzu⟩⟩
  let T : Finset (Fin 67) := {u,v,w}
  let N (x : Fin 67) := H.filter (Bare G x)
  have hT3 : T.card = 3 := by
    change (insert u ({v,w} : Finset (Fin 67))).card = 3
    rw [card_insert_of_notMem (by simp [huv.ne,hwu.ne.symm]),card_pair hwv.ne.symm]
  have hTH : T ⊆ H := insert_subset hu (insert_subset hvH (singleton_subset_iff.mpr hwH))
  have hAdj (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ T) (hne : x ≠ y) : G.Adj x y := by
    simp only [T,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | exact huv | exact huv.symm | exact hwu | exact hwu.symm | exact hwv | exact hwv.symm
  have hSub (x : Fin 67) (hx : x ∈ T) : N x ⊆ H \ T := by
    intro y hy
    obtain ⟨hyH,hb⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hyH,?_⟩
    intro hyT
    have hNot : ∀ z ∈ T, z ≠ x → z ≠ y → False := by
      intro z hz hzx hzy
      exact hb.2 ⟨z,hAdj z hz x hx hzx,hAdj z hz y hyT hzy⟩
    have hPair : ({x,y} : Finset (Fin 67)) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hyT)
    have hOther : (T \ ({x,y} : Finset (Fin 67))).Nonempty := by
      have hC := card_sdiff_of_subset hPair
      rw [card_pair hb.1.ne,hT3] at hC
      exact card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := hOther
    obtain ⟨hzT,hzP⟩ := mem_sdiff.mp hz
    exact hNot z hzT (fun h => hzP (mem_insert.mpr (Or.inl h)))
      (fun h => hzP (mem_insert.mpr (Or.inr (mem_singleton.mpr h))))
  have hSize (x : Fin 67) (hx9 : bareDegree G x = 9) (hx5 : spokes G H x ≤ 5) : 4 ≤ (N x).card := by
    obtain ⟨h1,h2⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [h2] at h1
    change (N x).card + _ = _ at h1
    omega
  have hUV : Disjoint (N u) (N v) := disjoint_bare_neighbor_filters_of_adj huv
  have hUW : Disjoint (N u) (N w) := disjoint_bare_neighbor_filters_of_adj hwu.symm
  have hVW : Disjoint (N v) (N w) := disjoint_bare_neighbor_filters_of_adj hwv.symm
  have ht := card_le_card (union_subset
    (union_subset (hSub u (by simp [T])) (hSub v (by simp [T]))) (hSub w (by simp [T])))
  change ((N u ∪ N v) ∪ N w).card ≤ (H \ T).card at ht
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hUW,hVW⟩),
    card_union_of_disjoint hUV,card_sdiff_of_subset hTH,hH,hT3] at ht
  have hsu := hSize u hu9 hu5.le
  have hsv := hSize v hv9 hv5
  have hsw := hSize w hw9 hw5
  omega

#print axioms pure_nine_five_of_nine_six_purity_and_extra_grades

open Classical in
theorem rank_eleven_six_spoke_nine_five_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu5 : spokes G H u = 5) : PureAt G u := by
  have hDef (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 9 + (6 - spokes G H x) :=
    (hGrade x hx).trans (Nat.le_add_right _ _)
  apply pure_nine_five_of_nine_six_purity_and_extra_grades hH hSp
    (fun x hx hx9 hx6 => rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp hDef hx hx9 hx6)
    hu hu9 hu5
  intro v hv hn
  let N := ManyHigh.bareRow G u ∩ H
  have hN : N.card = 4 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change N.card + spokes G H u = bareDegree G u at h
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨hwA,hwH⟩ := mem_inter.mp hw
  obtain ⟨hvH,hv9,_⟩ := rank_eleven_six_spoke_nine_five_impure_forces_grade_nine_mates
    c hH hAlpha hSp hGrade hu hu9 hu5 hv hn hwH (mem_filter.mp hwA).2
  exact ⟨hvH,hv9⟩

#print axioms rank_eleven_six_spoke_nine_five_pure
end Erdos151.Order67
