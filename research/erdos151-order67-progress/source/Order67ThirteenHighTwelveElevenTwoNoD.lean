import Order67ThirteenHighTwelveElevenTwoTripleFinish

/-! Excluding (10,6) highs in the presence of an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- An (11,2) hub excludes every (10,6) high. -/
theorem rank_twelve_eleven_two_no_ten_six_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6) : False := by
  let B := bareRow G u
  let C := bareRow G q
  let S := C ∩ H
  let T := S ∩ B
  have hqB : q ∉ B := by
    intro hqB
    exact rank_twelve_eleven_two_no_ten_six_neighbor c hH hAlpha hSpokes huH hu11 hu2 hqH
      (mem_filter.mp hqB).2 hq10 hq6
  have hqu : q ≠ u := by intro he; subst q; omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huC : u ∉ C := by
    intro huC
    have hquBare := (mem_filter.mp huC).2
    exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hquBare.1.symm, fun ⟨z, huz, hqz⟩ => hquBare.2 ⟨z, hqz, huz⟩⟩⟩)
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 9 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hSOut : (S \ B).card ≤ 2 := by
    have hs : S \ B ⊆ ((H \ B).erase u).erase q := by
      intro x hx
      have hxS := (mem_sdiff.mp hx).1
      have hxB := (mem_sdiff.mp hx).2
      have hxC := (mem_inter.mp hxS).1
      have hxH := (mem_inter.mp hxS).2
      have hxu : x ≠ u := fun he => huC (he ▸ hxC)
      have hxq : x ≠ q := fun he => hqC (he ▸ hxC)
      exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
    have hqOut : q ∈ (H \ B).erase u := mem_erase.mpr ⟨hqu, mem_sdiff.mpr ⟨hqH, hqB⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hqOut, card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at hc
    omega
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC10 : C.card = 10 := (bare_row_card q).trans hq10
  have hS4 : S.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
    omega
  have hT2 : 2 ≤ T.card := by
    have hc := card_sdiff_add_card_inter S B
    change (S \ B).card + T.card = S.card at hc
    omega
  have hRet : bareContacts G (C \ H) q = 6 := by
    have he : bareContacts G (C \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C q = 10 := by
    change (C.filter (Bare G q)).card = 10
    have he : C.filter (Bare G q) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hNotLocal : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
    have hEach : ∀ x ∈ S, bareDegree G x + (if x ∈ B then 2 else 0) ≤ 11 := by
      intro x hx
      by_cases hxB : x ∈ B
      · have hb := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2
          (mem_inter.mp hx).2 (mem_filter.mp hxB).2
        simp only [if_pos hxB]
        omega
      · have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2
        simpa [hxB] using hb
    have hHigh := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
    simp only [sum_const, smul_eq_mul] at hHigh
    have hTEq : S.filter (· ∈ B) = T := by ext x; simp [T]
    rw [hTEq] at hHigh
    have hLow := sum_le_sum (s := C \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter C H
    change (C \ H).card + S.card = C.card at hCards
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show C ∩ H ⊆ C from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ C \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
    have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqC⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStep
  simp only [sdiff_empty] at hAllDrop
  have hJRet : 5 ≤ bareContacts G (J \ H) q := by omega
  have hJAll : 9 ≤ bareContacts G J q := by omega
  have hChain : EnlargementChain C J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  change (C ∩ H).card = 4 at hS4
  obtain ⟨hTypes, _⟩ := rank_twelve_eleven_six_highs_terminal_types c hH hAlpha hSpokes
    hqH hJ hJ11 (by omega) hJRet hJAll
  have hTLost : (T \ J).card ≤ 1 := by
    have hs : T \ J ⊆ C \ J := by
      intro x hx
      have hxT := (mem_sdiff.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_inter.mp hxT).1).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hs).trans hStep.lost
  have hSome : (T ∩ J).Nonempty := by
    by_contra hn
    have he : T ∩ J = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hc := card_sdiff_add_card_inter T J
    simp [he] at hc
    omega
  obtain ⟨x, hx⟩ := hSome
  have hxT := (mem_inter.mp hx).1
  have hxJ := (mem_inter.mp hx).2
  have hxS := (mem_inter.mp hxT).1
  have hxB := (mem_inter.mp hxT).2
  have hxH := (mem_inter.mp hxS).2
  have hux : Bare G u x := (mem_filter.mp hxB).2
  have hCap := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hux
  have hNo := rank_twelve_eleven_two_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu2 hxH hux
  rcases hTypes x (mem_inter.mpr ⟨hxJ, hxH⟩) with ⟨hb, _⟩ | ⟨hb, hc⟩
  · omega
  · exact hNo hb hc

#print axioms rank_twelve_eleven_two_no_ten_six_high
end Erdos151.Order67
