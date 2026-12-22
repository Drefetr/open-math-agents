import Order67ThirteenHighTwelveElevenTwoNearElevenGeneral

/-! Seven-spoke probes of an independent external triple. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- An independent external triple of deficit at most two contains no (9,7)
high. -/
theorem rank_twelve_eleven_two_independent_external_triple_no_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hWind : G.IsIndepSet ((H \ bareRow G u).erase u))
    (hDelta : (∑ x ∈ (H \ bareRow G u).erase u, (7 - spokes G H x)) ≤ 2)
    (hqW : q ∈ (H \ bareRow G u).erase u)
    (hq9 : bareDegree G q = 9) (hq7 : spokes G H q = 7) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let C := bareRow G q
  let S := C ∩ H
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hqu : q ≠ u := ne_of_mem_erase hqW
  have hWCap := rank_twelve_eleven_two_independent_external_triple_grade_le_nine c hH hAlpha hSpokes
    huH hu11 hu2 hWind hDelta
  have hSsub : S ⊆ B := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp hxC).2
    by_contra hxB
    by_cases hxu : x = u
    · subst x
      exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      exact hWind hqW hxW hqx.1.ne hqx.1
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC9 : C.card = 9 := (bare_row_card q).trans hq9
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS2 : S.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
    omega
  have hRet : bareContacts G (C \ H) q = 7 := by
    have he : bareContacts G (C \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C q = 9 := by
    change (C.filter (Bare G q)).card = 9
    have he : C.filter (Bare G q) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC9]
  have hNotLocal : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor : 52 ≤ effective G C := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal hC9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := C) (r := 9) (by
      intro x hx
      exact rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2
        (mem_inter.mp hx).2 (mem_filter.mp (hSsub hx)).2)
    have hCards := card_sdiff_add_card_inter C H
    have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqC⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
    change (C \ H).card + S.card = C.card at hCards
    change (∑ x ∈ C, bareDegree G x) ≤ 5 * (C \ H).card + 9 * S.card at hUpper
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hJ10 : J.card = 10 := by rw [hStep.size, hC9]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStep
  simp only [sdiff_empty] at hAllDrop
  have hJRet : 6 ≤ bareContacts G (J \ H) q := by omega
  have hJAll : 8 ≤ bareContacts G J q := by omega
  have hqJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) q)
  have hChain : EnlargementChain C J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  change (C ∩ H).card = 2 at hS2
  have hWidth4 : (J ∩ H).card ≤ 4 := by omega
  have hJLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hNot
    have hK11 : K.card = 11 := by rw [hStep2.size, hJ10]
    have hDrop2 := low_contacts_drop_at_most_one (H := H) q hStep2
    have hChain2 : EnlargementChain J K 1 := .step hStep2.size hStep2.lost (.refl K)
    have hKWidth := enlargement_chain_high_count (H := H) hChain2
    exact rank_twelve_eleven_two_other_high_no_eleven_width_six_retaining_five c hH hAlpha hSpokes
      huH hu11 hu2 hqH hqu hK hK11 (by omega) (by omega)
  have hSLost : (S \ J).card ≤ 1 := by
    have hs : S \ J ⊆ C \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hs).trans hStep.lost
  have hS2s : S.card = 2 := hS2
  have hSome : (S ∩ J).Nonempty := by
    by_contra hn
    have he : S ∩ J = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hc := card_sdiff_add_card_inter S J
    simp [he, hS2s] at hc
    omega
  have huJ : u ∉ J := by
    intro huJ
    obtain ⟨x, hx⟩ := hSome
    have hxS := (mem_inter.mp hx).1
    have hxJ := (mem_inter.mp hx).2
    have hux := (mem_filter.mp (hSsub hxS)).2.1
    exact hJ huJ hxJ hux.ne hux
  have hGrade (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 9 := by
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_cases hxB : x ∈ B
    · exact rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2
        hxH (mem_filter.mp hxB).2
    · have hxu : x ≠ u := fun he => huJ (he ▸ hxJ)
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      exact hWCap x hxW
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hJLocal hJ10
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 9) hGrade
  have hCards := card_sdiff_add_card_inter J H
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  omega

#print axioms rank_twelve_eleven_two_independent_external_triple_no_nine_seven
end Erdos151.Order67
