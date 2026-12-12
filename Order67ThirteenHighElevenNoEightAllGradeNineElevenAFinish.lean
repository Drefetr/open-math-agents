import Order67ThirteenHighElevenNoEightAllGradeNineElevenAWidthSevenCrossing
import Order67ThirteenHighElevenOneUnconditional
import Order67ThirteenHighElevenZeroACount

/-! The selected low spokes exceed the width-seven terminal budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open scoped Classical

theorem rank_eleven_eleven_a_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v = 9)
    (hA11 : (H.filter (fun v => spokes G H v = 7)).card = 11) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  change A.card = 11 at hA11
  have hD2 : (H \ A).card = 2 := by
    rw [card_sdiff_of_subset (show A ⊆ H from filter_subset _ _),hH,hA11]
  obtain ⟨p,q,hpq,hDPair⟩ := card_eq_two.mp hD2
  have hpD : p ∈ H \ A := by rw [hDPair]; simp
  have hqD : q ∈ H \ A := by rw [hDPair]; simp
  obtain ⟨hpH,hpA⟩ := mem_sdiff.mp hpD
  obtain ⟨hqH,hqA⟩ := mem_sdiff.mp hqD
  have hp6 : spokes G H p ≤ 6 := by
    have hpN : spokes G H p ≠ 7 := fun h => hpA (mem_filter.mpr ⟨hpH,h⟩)
    have := hSp p hpH
    omega
  have hq6 : spokes G H q ≤ 6 := by
    have hqN : spokes G H q ≠ 7 := fun h => hqA (mem_filter.mpr ⟨hqH,h⟩)
    have := hSp q hqH
    omega
  obtain ⟨hpEq,hqEq,_⟩ := rank_eleven_eleven_a_exception_spokes_eq_six
    ctx hH hAlpha hSp hGrade hpH hqH hpq hp6 hq6 hA11 hDPair
  obtain ⟨_,_,hLowProfile⟩ := rank_eleven_all_grade_nine_eleven_a_low_profile
    ctx hH hAlpha hSp hGrade hpH hqH hpq hpEq hqEq hA11 hDPair
  obtain ⟨K,hK,hK11,hLoc,hW7,hP,_⟩ := rank_eleven_eleven_a_width_seven_crossing
    ctx hH hAlpha hSp hGrade hpH hqH hpq hp6 hq6 hA11 hDPair
  let L := K \ H
  let P := L.filter (Bare G p)
  have hPH : bareContacts G H p = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    rw [(ManyHigh.bare_row_cut (G := G) (H := H) p).2,hGrade p hpH,hpEq] at h
    omega
  have hPS : bareContacts G (K ∩ H) p ≤ bareContacts G H p :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hPSplit := bareContacts_partition (G := G) (I := K) (H := H) p
  have hP3 : 3 ≤ P.card := by
    change 3 ≤ bareContacts G (K \ H) p
    omega
  have hP4 := sum_le_sum (s := P) (f := fun _ => 4) (g := bareContacts G H) (fun l hl => by
    obtain ⟨hlL,hpl⟩ := mem_filter.mp hl
    have hlH := (mem_sdiff.mp hlL).2
    exact hLowProfile l (mem_sdiff.mpr ⟨mem_univ _,hlH⟩) (Or.inl hpl))
  rw [sum_const,smul_eq_mul] at hP4
  have hLsum := sum_le_sum_of_subset_of_nonneg (f := bareContacts G H)
    (show P ⊆ L from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hEqual : (∑ l ∈ L, bareContacts G H l) = ∑ x ∈ H \ K, bareContacts G L x := by
    rw [← sum_bareContacts_comm (G := G) L (H \ K)]
    apply sum_congr rfl
    intro l hl
    apply congrArg card
    ext x
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun ⟨hx,hlx⟩ => ⟨⟨hx,fun hxK => hK (mem_sdiff.mp hl).1 hxK hlx.1.ne hlx.1⟩,hlx⟩,
      fun ⟨⟨hx,_⟩,hlx⟩ => ⟨hx,hlx⟩⟩
  have hBudget := effective_sum_add_low_contacts_to_highs_le (H := H) hK
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
  change effective G K + (∑ x ∈ H \ K, bareContacts G L x) ≤
    5 * L.card + (∑ x ∈ K ∩ H, spokes G H x) + 2 * (H \ K).card at hBudget
  have hFloor := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hK hLoc hK11
  change 74 ≤ effective G K at hFloor
  have hSpSum := sum_le_sum (s := K ∩ H) (g := fun _ => 7) (fun x hx => hSp x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul,hW7] at hSpSum
  have hPart := card_sdiff_add_card_inter K H
  change L.card + (K ∩ H).card = K.card at hPart
  have hY := card_sdiff_add_card_inter H K
  rw [inter_comm H K] at hY
  omega

#print axioms rank_eleven_eleven_a_impossible

theorem thirteen_high_rank_eleven_all_grade_nine_a_count_le_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    (∀ x ∈ H, bareDegree G x = 9) → (H.filter (fun x => spokes G H x = 7)).card ≤ 10 := by
  intro H hGrade
  have hH : H.card = 13 := hCount
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have hIso := rank_eleven_eight_spoke_highs_empty ctx hH hAlpha
  have hSp7 (x : Fin 67) (hx : x ∈ H) : spokes G H x ≤ 7 := by
    have h8 := hSp x hx
    by_contra! hMore
    have hxIso : x ∈ isolates G H := mem_filter.mpr ⟨hx,by omega⟩
    rw [hIso] at hxIso
    exact notMem_empty x hxIso
  have hUp := rank_eleven_zero_eights_a_count_le_eleven ctx hH hAlpha (by rw [hIso,card_empty])
  have hEq : H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7) = H.filter (fun x => spokes G H x = 7) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hGrade x h.1,h.2⟩⟩
  rw [hEq] at hUp
  by_contra! hMore
  exact rank_eleven_eleven_a_impossible ctx hH hAlpha hSp7 hGrade (by omega)

#print axioms thirteen_high_rank_eleven_all_grade_nine_a_count_le_ten
end Erdos151.Order67
