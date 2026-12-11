import Order67ThirteenHighElevenUniqueSmallHubNoOldA
/-! A unique small hub has at least four grade-eight seven-spoke leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_four_old_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    let S := H.filter (Bare G p)
    4 ≤ (S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card := by
  let S := H.filter (Bare G p)
  let L := S.filter (fun x => spokes G H x = 7)
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hEq : bareRow G p ∩ H = S := by ext x; simp [S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hEq).1
  unfold sevenDeficit at hHub
  rw [hEq] at hHub
  have hOther : (S \ L).card ≤ ∑ x ∈ S, (7 - spokes G H x) := by
    have hh := sum_le_sum (s := S \ L) (f := fun _ => (1 : ℕ))
      (g := fun x => 7 - spokes G H x) (by
        intro x hx
        have hxS := (mem_sdiff.mp hx).1
        have hxH := (mem_filter.mp hxS).1
        have hxnot := (mem_sdiff.mp hx).2
        have hn : spokes G H x ≠ 7 := by intro he; exact hxnot (mem_filter.mpr ⟨hxS,he⟩)
        have hc := c.spokesCap x hxH
        have height : spokes G H x ≠ 8 := by
          intro he
          have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
          omega
        omega)
    have hsum : (∑ x ∈ S \ L, (7 - spokes G H x)) ≤ ∑ x ∈ S, (7 - spokes G H x) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    have hsmall : (S \ L).card ≤ ∑ x ∈ S \ L, (7 - spokes G H x) := by simpa using hh
    omega
  have hParts := card_sdiff_add_card_inter S L
  have hLsub : L ⊆ S := filter_subset _ _
  rw [inter_eq_right.mpr hLsub] at hParts
  have hL4 : 4 ≤ L.card := by omega
  have hLeaf (x : Fin 67) (hx : x ∈ L) : bareDegree G x = 8 ∧ spokes G H x = 7 := by
    have hxS := (mem_filter.mp hx).1
    have hx7 := (mem_filter.mp hx).2
    have hxH := (mem_filter.mp hxS).1
    have hpx := (mem_filter.mp hxS).2
    have hxp : x ≠ p := hpx.1.ne.symm
    have hh := hUnique x hxH hxp
    have hn10 := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 hp2 hUnique hxS
    have hn9 : bareDegree G x ≠ 9 := fun he =>
      rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 hp2 hUnique hxS he hx7
    obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hRow] at hCut
    have hrev : Bare G x p := ⟨hpx.1.symm,fun ⟨z,hzx,hzp⟩ => hpx.2 ⟨z,hzp,hzx⟩⟩
    have hContact : 1 ≤ bareContacts G H x := by
      change 1 ≤ (H.filter (Bare G x)).card
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,hrev⟩⟩
    omega
  have hLsubLeaf : L ⊆ S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hLeaf x hx⟩
  exact hL4.trans (card_le_card hLsubLeaf)
#print axioms rank_eleven_unique_small_hub_four_old_leaves
end Erdos151.Order67
