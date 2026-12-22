import Order67ThirteenHighTwelveElevenTwoTripleD

/-! Excluding the (9,7) neighbor of an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- A rank-twelve (11,2) high has no (9,7) high bare neighbor. -/
theorem rank_twelve_eleven_two_no_nine_seven_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 9 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hW3 : W.card = 3 := by
    change ((H \ B).erase u).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hTriple := rank_twelve_eleven_two_nine_seven_forces_external_triple c hH hAlpha hSpokes
    huH hu11 hu2 hvH huv hv9 hv7
  have hWind : G.IsIndepSet W := hTriple.2.1
  obtain ⟨q, hqW, hq10, hq5, hOther⟩ :=
    rank_twelve_eleven_two_nine_seven_external_triple_profile c hH hAlpha hSpokes huH hu11 hu2 hvH huv hv9 hv7
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hqu : q ≠ u := ne_of_mem_erase hqW
  let C := bareRow G q
  let S := C ∩ H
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
  have hC10 : C.card = 10 := (bare_row_card q).trans hq10
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS5 : S.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
    omega
  have hRet : bareContacts G (C \ H) q = 5 := by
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
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := C) (r := 9) (by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hux : Bare G u x := (mem_filter.mp (hSsub hx)).2
      exact rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hux)
    have hCards := card_sdiff_add_card_inter C H
    have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqC⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
    change (C \ H).card + S.card = C.card at hCards
    change (∑ x ∈ C, bareDegree G x) ≤ 5 * (C \ H).card + 9 * S.card at hUpper
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStep
  simp only [sdiff_empty] at hAllDrop
  have hJRet : 4 ≤ bareContacts G (J \ H) q := by omega
  have hJAll : 9 ≤ bareContacts G J q := by omega
  have hqJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) q)
  have hJLocal : OrdinaryLocal G J := retained_contacts_local_of_successor_cap hqH hJ (k := 2) (by omega)
    (fun K hK hKsize hqK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hqK)
  have hJFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  have hChain : EnlargementChain C J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  change (C ∩ H).card = 5 at hS5
  have hJWidth7 : (J ∩ H).card ≤ 7 := by omega
  have hSLost : (S \ J).card ≤ 1 := by
    have hs : S \ J ⊆ C \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hs).trans hStep.lost
  have hSJ4 : 4 ≤ (S ∩ J).card := by
    have hc := card_sdiff_add_card_inter S J
    change S.card = 5 at hS5
    omega
  have huJ : u ∉ J := by
    intro huJ
    have hNon : (S ∩ J).Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hNon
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
    · have hxu : x ≠ u := fun e => huJ (e ▸ hxJ)
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hxq : x ≠ q := fun e => hqJ (e ▸ hxJ)
      exact le_of_eq (hOther x hxW hxq).1
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 9) hGrade
  have hCards := card_sdiff_add_card_inter J H
  let R := (J ∩ H) ∩ B
  have hExt : ((J ∩ H) \ B).card ≤ 2 := by
    have hs : (J ∩ H) \ B ⊆ W.erase q := by
      intro x hx
      have hxJH := (mem_sdiff.mp hx).1
      have hxB := (mem_sdiff.mp hx).2
      have hxJ := (mem_inter.mp hxJH).1
      have hxH := (mem_inter.mp hxJH).2
      have hxu : x ≠ u := fun e => huJ (e ▸ hxJ)
      have hxq : x ≠ q := fun e => hqJ (e ▸ hxJ)
      exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hqW, hW3] at hc
    omega
  have hR : (J ∩ H).card ≤ R.card + 2 := by
    have hc := card_sdiff_add_card_inter (J ∩ H) B
    change ((J ∩ H) \ B).card + R.card = (J ∩ H).card at hc
    omega
  have hCenterU : R.card ≤ bareContacts G J u := by
    have hs : R ⊆ J.filter (Bare G u) := by
      intro x hx
      have hxJH := (mem_inter.mp hx).1
      have hxB := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨(mem_inter.mp hxJH).1, (mem_filter.mp hxB).2⟩
    exact card_le_card hs
  have hEx := add_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqJ⟩)
    (mem_sdiff.mpr ⟨mem_univ _, huJ⟩) hqu
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  omega

#print axioms rank_twelve_eleven_two_no_nine_seven_neighbor
end Erdos151.Order67
