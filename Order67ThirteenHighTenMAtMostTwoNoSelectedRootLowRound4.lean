import Order67ThirteenHighTenMAtMostTwoNoSelectedRootExcessRound4
/-! Exact low-anchor structure of the grade-nine rooted maximum row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_grade_nine_root_low_anchors_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {v w : Fin 67} {K : Finset (Fin 67)}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hvK : v ∉ K) (hKeep : 8 ≤ bareContacts G K v)
    (hKeepLow : 5 ≤ bareContacts G (K \ H) v)
    (hwK : w ∈ K) (hwH : w ∈ H) (hw8 : bareDegree G w = 8)
    (hWidth : (K ∩ H).card = 5) :
    (∀ x ∈ K \ H, bareDegree G x = 5 ∧ Bare G v x) ∧
      bareContacts G (K ∩ H) v = 3 ∧
      (∀ x ∉ K, x ≠ v → bareContacts G K x ≤ 2) := by
  have hLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  obtain ⟨_,hTotal,hOthers,_,hLowSum⟩ :=
    thirteen_ten_grade_nine_successor_zero_other_excess_round4 hG hNo14 hLow hB hK hLocal hK10 hvK hKeep hwK hwH hw8 hWidth
  let L := K \ H
  have hL5 : L.card = 5 := by
    have hh := card_sdiff_add_card_inter K H
    change L.card + (K ∩ H).card = K.card at hh
    omega
  have hEach (x : Fin 67) (hx : x ∈ L) : bareDegree G x ≤ 5 := hLow x (mem_sdiff.mp hx).2
  have hSumEq : (∑ x ∈ L, bareDegree G x) = ∑ _x ∈ L, (5 : ℕ) := by
    change (∑ x ∈ L, bareDegree G x) = 25 at hLowSum
    simp [hL5,hLowSum]
  have hGrades (x : Fin 67) (hx : x ∈ L) : bareDegree G x = 5 :=
    (sum_eq_sum_iff_of_le hEach).mp hSumEq x hx
  have hFilter : L.filter (Bare G v) = L := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    have hh := card_filter_le L (Bare G v)
    change bareContacts G L v ≤ L.card at hh
    change 5 ≤ bareContacts G L v at hKeepLow
    change L.card ≤ bareContacts G L v
    omega
  have hAllBare (x : Fin 67) (hx : x ∈ L) : Bare G v x := by
    have hx' : x ∈ L.filter (Bare G v) := hFilter.symm ▸ hx
    exact (mem_filter.mp hx').2
  let T := K ∩ H
  have hLDisj : Disjoint (L.filter (Bare G v)) (T.filter (Bare G v)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_inter.mp (mem_filter.mp hy).1).2
  have hUnion : L.filter (Bare G v) ∪ T.filter (Bare G v) = K.filter (Bare G v) := by
    ext x
    simp only [mem_union,L,T,mem_filter,mem_sdiff,mem_inter]
    constructor
    · rintro (⟨⟨hx,_⟩,hb⟩ | ⟨⟨hx,_⟩,hb⟩) <;> exact ⟨hx,hb⟩
    · rintro ⟨hx,hb⟩
      by_cases hh : x ∈ H
      · exact Or.inr ⟨⟨hx,hh⟩,hb⟩
      · exact Or.inl ⟨⟨hx,hh⟩,hb⟩
  have hSplit : bareContacts G K v = bareContacts G L v + bareContacts G T v := by
    unfold bareContacts
    rw [← hUnion,card_union_of_disjoint hLDisj]
  have hLContact : bareContacts G L v = 5 := by
    change (L.filter (Bare G v)).card = 5
    rw [hFilter,hL5]
  refine ⟨?_,?_,hOthers⟩
  · intro x hx
    exact ⟨hGrades x hx,hAllBare x hx⟩
  · change bareContacts G T v = 3
    omega
#print axioms thirteen_ten_grade_nine_root_low_anchors_round4
end
end Erdos151.Order67.ElevenHighThirteen
