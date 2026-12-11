import Order67ThirteenHighElevenOneStarCap

/-! Saturation of the bare neighborhood of a grade-eleven, four-spoke hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_four_spoke_eleven_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) :
    let S := H.filter (Bare G p)
    (∀ x ∈ S, bareDegree G x = 9) ∧
      ∀ x ∉ bareRow G p, x ≠ p → bareContacts G (bareRow G p) x ≤ 2 := by
  intro S
  let B := bareRow G p
  have hB := TwelveHighUpper.bare_row_independent (G := G) p
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hLoc := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hEff : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLoc hB11
  have hpB : p ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContact : bareContacts G B p = 11 := by
    unfold bareContacts
    have he : B.filter (Bare G p) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    rw [he,hB11]
  have hBS : B ∩ H = S := by ext x; simp [B,S,bareRow,and_comm]
  have hS7 : S.card = 7 := by
    obtain ⟨h,_⟩ := bare_row_cut (G := G) (H := H) p
    change (B ∩ H).card + spokes G H p = bareDegree G p at h
    rw [hBS,hp4,hp11] at h
    omega
  have hGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 :=
    rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hx
  have hHi := sum_le_sum (s := S) (g := fun _ => 9) hGrade
  have hLo := sum_le_sum (s := B \ H) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hS7] at hHi
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left,hBS] at hPart
  have hCard := card_sdiff_add_card_inter B H
  rw [hBS,hS7,hB11] at hCard
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    (∑ x ∈ univ \ B, (bareContacts G B x - 2)) at hRaw
  have hpO : p ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ p,hpB⟩
  have hEx := sum_erase_add (f := fun x => bareContacts G B x - 2) (univ \ B) hpO
  rw [hContact] at hEx
  constructor
  · intro x hx
    have hRest := sum_le_sum (s := S.erase x) (g := fun _ => 9)
      (fun y hy => hGrade y (mem_erase.mp hy).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hS7] at hRest
    have hh := sum_erase_add (f := bareDegree G) S hx
    have := hGrade x hx
    omega
  · intro x hx hxp
    have hxO : x ∈ (univ \ B).erase p := mem_erase.mpr ⟨hxp,mem_sdiff.mpr ⟨mem_univ x,hx⟩⟩
    have hh := single_le_sum (s := (univ \ B).erase p) (f := fun y => bareContacts G B y - 2)
      (fun _ _ => Nat.zero_le _) hxO
    change bareContacts G B x ≤ 2
    omega

#print axioms rank_eleven_one_eight_four_spoke_eleven_rows
end Erdos151.Order67
