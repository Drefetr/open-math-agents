import Order67ThirteenHighElevenTwoTenSixRows
import Order67ThirteenHighElevenTwoElevenStar

/-! A grade-eleven three-spoke root cannot have a (10,6) high in an independent residual class. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_residual_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2)
    (hp : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3) :
    let U := isolates G H
    let S := H.filter (Bare G p)
    let W := (H \ insert p U) \ S
    G.IsIndepSet W → w ∈ W → bareDegree G w = 10 → spokes G H w = 6 → False := by
  intro U S W hW hw hw10 hw6
  let I := bareRow G p
  let J := bareRow G w
  obtain ⟨hpU,_,_,_,_,hpAdj⟩ := rank_eleven_two_eights_grade_eleven_high_split c hH hAlpha hTwo hp hp11
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hn : I.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hI : G.IsIndepSet I := TwelveHighUpper.bare_row_independent p
  have huI : p ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hIU : I ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hIso x (mem_inter.mp hx).2 p hp (mem_filter.mp (mem_inter.mp hx).1).2.1.symm
  have hRet : bareContacts G (I \ H) p = 3 := by
    have he : (I \ H).filter (Bare G p) = (lows H).filter (Bare G p) := by
      ext x
      simp [I,bareRow,lows,and_comm]
    change ((I \ H).filter (Bare G p)).card = 3
    rw [he]
    exact hp3
  have hf : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI (ordinary_local_of_maximum_independent hI (hn.trans hAlpha.symm)) hn
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hI (mem_sdiff.mpr ⟨hp,huI⟩)
  rw [hRet,hn,hTwo,hIU,card_empty,if_neg hpU] at hMark
  have hδ : sevenDeficit G H I = 0 := by omega
  have hS7 (x : Fin 67) (hx : x ∈ S) : spokes G H x = 7 := by
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    have hxU : x ∉ U := fun h => hIso x h p hp hpx.1.symm
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hxI : x ∈ I ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,hxH⟩
    have hh := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hxI
    change 7 - spokes G H x ≤ sevenDeficit G H I at hh
    have := c.spokesCap x hxH
    omega
  have hwH : w ∈ H := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
  have hwNoP : ¬G.Adj p w := fun h => (mem_sdiff.mp hw).2 ((hpAdj w hwH).1 h)
  have hSub : J ∩ H ⊆ S := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hwx := (mem_filter.mp hxJ).2
    have hxX : x ∈ H \ insert p U := by
      refine mem_sdiff.mpr ⟨hxH,?_⟩
      intro h
      rcases mem_insert.mp h with h | h
      · exact hwNoP (h ▸ hwx.1.symm)
      · exact hIso x h w hwH hwx.1.symm
    by_contra hn
    exact hW hw (mem_sdiff.mpr ⟨hxX,hn⟩) hwx.1.ne hwx.1
  have hJ : G.IsIndepSet J := TwelveHighUpper.bare_row_independent w
  have hJ10 : J.card = 10 := (TwelveHighUpper.bare_row_card w).trans hw10
  have hJ4 : (J ∩ H).card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) w).1
    change (J ∩ H).card + spokes G H w = bareDegree G w at hh
    omega
  have hwJ : w ∉ J := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContact : bareContacts G J w = 10 := by
    have hh : J.filter (Bare G w) = J := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (J.filter (Bare G w)).card = 10
    rw [hh,hJ10]
  have hNotLocal : ¬OrdinaryLocal G J := by
    intro hLoc
    have heff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
    have hHi := sum_le_sum (f := bareDegree G) (s := J ∩ H) (g := fun _ => 9) (fun x hx => by
      have h7 := hS7 x (hSub hx)
      have h16 := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha (mem_inter.mp hx).2
        (by omega : spokes G H x ≠ 8)
      omega)
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hSum
    have hCards := card_sdiff_add_card_inter J H
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ w,hwJ⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    omega
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
  obtain ⟨_,_,_,hRows⟩ := rank_eleven_two_eights_ten_six_successor_rows c hH hAlpha hTwo hwH hw10 hw6 hK hChain
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (J ∩ H).card by omega)
  have hx6 := (hRows x (mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩)).2.2
  have hx7 := hS7 x (hSub hx)
  omega

#print axioms rank_eleven_two_eights_grade_eleven_residual_no_ten_six
end Erdos151.Order67
