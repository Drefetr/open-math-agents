import Order67ThirteenHighTwelveNoEightLowTenAThirty
import Order67ThirteenHighTwelveNoEightLowTenSixAAllD

/-! A four-private-low bound for every D contradicts the 54 available lows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (exclusiveLows)

open Classical in
noncomputable def lowTenDPrivate (G : SimpleGraph (Fin 67)) (H S : Finset (Fin 67))
    (p d : Fin 67) : Finset (Fin 67) :=
  (lows H).filter (fun x => Bare G d x ∧ ¬ Bare G p x ∧
    ∀ e ∈ S, e ≠ d → ¬ Bare G e x)

open Classical in
theorem rank_twelve_no_eight_low_ten_four_d_private_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hPrivate : ∀ d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p,
       4 ≤ (lowTenDPrivate G H ((H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) p d).card) : False := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let E := A.biUnion (exclusiveLows G H)
  let D := S.biUnion (lowTenDPrivate G H S p)
  let P := (lows H).filter (Bare G p)
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ _ at hRow
  have hS6 : S.card = 6 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  have hE30 : 30 ≤ E.card := rank_twelve_no_eight_low_ten_thirty_a_exclusive c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hP4 : P.card = 4 := by change spokes G H p = 4; exact hForced.1
  have hDisjD : (S : Set (Fin 67)).PairwiseDisjoint (lowTenDPrivate G H S p) := by
    intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro x hxd hxe
    have hxd' := (mem_filter.mp hxd).2
    have hxe' := (mem_filter.mp hxe).2
    exact hxd'.2.2 e he (Ne.symm hne) hxe'.1
  have hD24 : 24 ≤ D.card := by
    have hs := sum_le_sum hPrivate
    rw [sum_const, smul_eq_mul] at hs
    change S.card * 4 ≤ ∑ d ∈ S, (lowTenDPrivate G H S p d).card at hs
    rw [hS6] at hs
    change 24 ≤ (S.biUnion (lowTenDPrivate G H S p)).card
    rw [card_biUnion hDisjD]
    omega
  have hED : Disjoint E D := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxD
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxE
    obtain ⟨d, hd, hxd⟩ := mem_biUnion.mp hxD
    have hUnique := (mem_filter.mp hxa).2.2
    have hdBare := (mem_filter.mp hxd).2.1
    have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hd).2).1
    have hdA : d ∉ A := (mem_sdiff.mp (mem_erase.mp hd).2).2
    exact hdA ((hUnique d hdH hdBare) ▸ ha)
  have hEP : Disjoint E P := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxP
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxE
    have hpBare := (mem_filter.mp hxP).2
    have hEq := (mem_filter.mp hxa).2.2 p hpH hpBare
    have ha9 := (mem_filter.mp ha).2.1
    rw [← hEq] at ha9
    omega
  have hDP : Disjoint D P := by
    apply Finset.disjoint_left.mpr
    intro x hxD hxP
    obtain ⟨d, hd, hxd⟩ := mem_biUnion.mp hxD
    exact (mem_filter.mp hxd).2.2.1 (mem_filter.mp hxP).2
  have hSub : E ∪ D ∪ P ⊆ lows H := by
    intro x hx
    simp only [mem_union] at hx
    rcases hx with (hx | hx) | hx
    . obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxa).1
    . obtain ⟨d, hd, hxd⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxd).1
    . exact (mem_filter.mp hx).1
  have hCard := card_le_card hSub
  have hUnion : Disjoint (E ∪ D) P := disjoint_union_left.mpr ⟨hEP, hDP⟩
  rw [card_union_of_disjoint hUnion, card_union_of_disjoint hED] at hCard
  have hLows : (lows H).card = 54 := by
    simp [lows, card_sdiff, hH]
  omega

#print axioms rank_twelve_no_eight_low_ten_four_d_private_impossible
end Erdos151.Order67
