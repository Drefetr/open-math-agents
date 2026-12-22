import Order67ThirteenHighTwelveNoEightFiveASaturatedCrossing

/-! Six A highs are independent when a low-spoke grade ten exists. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_low_ten_no_a_bare_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hzH : z ∈ H) (hz9 : bareDegree G z = 9) (hz7 : spokes G H z = 7) : ¬ Bare G v z := by
  intro hvz
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  have hzA : z ∈ A := mem_filter.mpr ⟨ hzH, hz9, hz7 ⟩
  have hpNe : p ≠ v := by intro he; subst p; omega
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ G.IsIndepSet S at hRow
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  have hA6 : A.card = 6 := hForced.2
  have hS6 : S.card = 6 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hOthers := rank_twelve_no_eight_low_ten_a_edge_terminal_keeps_other_five c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal hzH hz9 hz7 hvz
  change A.erase v ⊆ J at hOthers
  let X := J ∩ A
  let Y := J ∩ S
  let O := S \ J
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hpJ : p ∉ J := by
    intro hpJ
    have hd := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
    have ht := single_le_sum (s := J ∩ H) (f := fun t => 7 - spokes G H t)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hpJ, hpH ⟩)
    omega
  have hXeq : X = A.erase v := by
    apply subset_antisymm
    . intro t ht
      have htJ := (mem_inter.mp ht).1
      have htA := (mem_inter.mp ht).2
      have htv : t ≠ v := by intro he; subst t; exact hvJ htJ
      exact mem_erase.mpr ⟨ htv, htA ⟩
    . intro t ht; exact mem_inter.mpr ⟨ hOthers ht, mem_of_mem_erase ht ⟩
  have hX5 : X.card = 5 := by rw [hXeq, card_erase_of_mem hvA, hA6]
  have hSH : S ⊆ H := fun t ht => (mem_sdiff.mp (mem_of_mem_erase ht)).1
  have hUnion : X ∪ Y = J ∩ H := by
    ext t
    simp only [X, Y, S, A, mem_union, mem_inter, mem_erase, mem_sdiff, mem_filter]
    constructor
    . intro ht
      rcases ht with h | h
      . exact ⟨ h.1, h.2.1 ⟩
      . exact ⟨ h.1, h.2.2.1 ⟩
    . intro ht
      by_cases he : bareDegree G t = 9 ∧ spokes G H t = 7
      . exact Or.inl ⟨ ht.1, ht.2, he ⟩
      . have htp : t ≠ p := by intro eq; subst t; exact hpJ ht.1
        exact Or.inr ⟨ ht.1, htp, ht.2, fun ha => he ha.2 ⟩
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro t htX htY
    exact (mem_sdiff.mp (mem_of_mem_erase (mem_inter.mp htY).2)).2 (mem_inter.mp htX).2
  have hXYcard := card_union_of_disjoint hXY
  rw [hUnion, hWidth, hX5] at hXYcard
  have hY1 : Y.card = 1 := by omega
  obtain ⟨ s, hsY ⟩ := card_pos.mp (by omega : 0 < Y.card)
  have hsJ := (mem_inter.mp hsY).1
  have hsS := (mem_inter.mp hsY).2
  have hsH := hSH hsS
  have hsNotA : s ∉ A := (mem_sdiff.mp (mem_of_mem_erase hsS)).2
  have hYeq : Y = {s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsY) (by simp [hY1])).symm
  have hO5 : O.card = 5 := by
    have hc := card_sdiff_add_card_inter S J
    change O.card + (S ∩ J).card = S.card at hc
    rw [inter_comm S J] at hc
    change O.card + Y.card = S.card at hc
    omega
  have hXsum : (∑ t ∈ X, bareDegree G t) = 45 := by
    calc
      _ = ∑ _t ∈ X, (9 : Nat) := by
        apply sum_congr rfl
        intro t ht
        exact (mem_filter.mp (mem_inter.mp ht).2).2.1
      _ = 45 := by simp [hX5]
  have hYsum : (∑ t ∈ Y, bareDegree G t) = bareDegree G s := by simp [hYeq]
  have hHighSum : (∑ t ∈ J ∩ H, bareDegree G t) = 45 + bareDegree G s := by
    rw [← hUnion, sum_union hXY, hXsum, hYsum]
  have hLow := sum_le_sum (s := J \ H) (fun t ht => c.lowGrade t (mem_sdiff.mp ht).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  have hPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ t ∈ J \ H, bareDegree G t) + (∑ t ∈ J ∩ H, bareDegree G t) = _ at hPart
  have hvEx := single_le_sum (s := univ \ J) (f := fun t => bareContacts G J t - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hvJ ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ t ∈ J, bareDegree G t) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hs9 : 9 ≤ bareDegree G s := by omega
  have hsCap := rank_twelve_no_eight_sharp_grade_deficit_bound c hH hAlpha hSpokes hsH
  have hsSpoke := hSpokes s hsH
  have hsDef : 1 ≤ 7 - spokes G H s := by
    by_contra hn
    have hs7 : spokes G H s = 7 := by omega
    have hsb9 : bareDegree G s = 9 := by omega
    exact hsNotA (mem_filter.mpr ⟨ hsH, hsb9, hs7 ⟩)
  have hsTerm := single_le_sum (s := J ∩ H) (f := fun t => 7 - spokes G H t)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hsJ, hsH ⟩)
  have hDelta1 : 1 ≤ ∑ t ∈ J ∩ H, (7 - spokes G H t) := by omega
  have hpContacts : bareContacts G (J ∩ H) p ≤ 1 := by
    have hsub : (J ∩ H).filter (Bare G p) ⊆ Y := by
      intro t ht
      have htJ := (mem_inter.mp (mem_filter.mp ht).1).1
      have htH := (mem_inter.mp (mem_filter.mp ht).1).2
      have hpt := (mem_filter.mp ht).2
      have htA : t ∉ A := by
        intro htA
        have htType := (mem_filter.mp htA).2
        exact rank_twelve_no_eight_nine_seven_no_ten_four_neighbor c hH hAlpha hSpokes
          hpH hp10 hp4 htH hpt htType.1 htType.2
      have htp : t ≠ p := hpt.1.ne.symm
      exact mem_inter.mpr ⟨ htJ, mem_erase.mpr ⟨ htp, mem_sdiff.mpr ⟨ htH, htA ⟩ ⟩ ⟩
    have hc := card_le_card hsub
    change bareContacts G (J ∩ H) p ≤ Y.card at hc
    omega
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨ hvH, hvJ ⟩)
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + (J ∩ H).card at hBudget
  have hDef : spokeDeficit G H J = (J ∩ H).card + ∑ t ∈ J ∩ H, (7 - spokes G H t) := by
    unfold spokeDeficit
    calc
      _ = ∑ t ∈ J ∩ H, (1 + (7 - spokes G H t)) := by
        apply sum_congr rfl
        intro t ht
        have hs := hSpokes t (mem_inter.mp ht).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hJ11, hH] at hBudget
  have hOcross : ∀ t ∈ O, 2 ≤ bareContacts G X t := by
    intro t ht
    have htS := (mem_sdiff.mp ht).1
    have htJ := (mem_sdiff.mp ht).2
    have htH := hSH htS
    have htv : t ≠ v := by
      intro he; subst t
      exact (mem_sdiff.mp (mem_of_mem_erase htS)).2 hvA
    have htp : t ≠ p := ne_of_mem_erase htS
    have hpMarked : p ∈ (H \ J).erase v := mem_erase.mpr ⟨ hpNe, mem_sdiff.mpr ⟨ hpH, hpJ ⟩ ⟩
    have htMarked : t ∈ (H \ J).erase v := mem_erase.mpr ⟨ htv, mem_sdiff.mpr ⟨ htH, htJ ⟩ ⟩
    have hPairSub : ({p,t} : Finset (Fin 67)) ⊆ (H \ J).erase v := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      . exact hpMarked
      . exact htMarked
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,t} : Finset (Fin 67))) (t := (H \ J).erase v)
      (f := fun r => 2 - bareContacts G (J ∩ H) r) hPairSub (by intros; omega)
    simp [Ne.symm htp] at hPair
    change (2 - bareContacts G (J ∩ H) p) + (2 - bareContacts G (J ∩ H) t) ≤ markedShortage G H J v at hPair
    have htLower : 2 ≤ bareContacts G (J ∩ H) t := by omega
    have he : (J ∩ H).filter (Bare G t) = X.filter (Bare G t) := by
      ext r
      simp only [mem_filter]
      constructor
      . intro hr
        have hrUnion : r ∈ X ∪ Y := hUnion.symm ▸ hr.1
        rcases mem_union.mp hrUnion with hrX | hrY
        . exact ⟨ hrX, hr.2 ⟩
        . exact False.elim ((hRow.2 htS (mem_inter.mp hrY).2 hr.2.1.ne) hr.2.1)
      . intro hr; exact ⟨ hUnion ▸ mem_union_left Y hr.1, hr.2 ⟩
    unfold bareContacts at htLower ⊢
    rw [he] at htLower
    exact htLower
  have hvO : v ∉ O := by
    intro hv
    have hvS := (mem_sdiff.mp hv).1
    exact (mem_sdiff.mp (mem_of_mem_erase hvS)).2 hvA
  have hOH : O ⊆ H := sdiff_subset.trans hSH
  have hzJ := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hvz ⟩, hzH ⟩)
  have hzX : z ∈ X := mem_inter.mpr ⟨ hzJ, hzA ⟩
  have hType : ∀ t ∈ X, bareDegree G t = 9 ∧ spokes G H t = 7 := by
    intro t ht
    exact (mem_filter.mp (mem_inter.mp ht).2).2
  have hzv : Bare G z v := ⟨ hvz.1.symm, fun ⟨ r, hzr, hvr ⟩ => hvz.2 ⟨ r, hvr, hzr ⟩ ⟩
  exact (rank_twelve_five_a_saturated_crossing_no_extra hX5 hO5 hOH hvH hvO hzX hType hOcross) hzv

#print axioms rank_twelve_no_eight_low_ten_no_a_bare_edge
end Erdos151.Order67
