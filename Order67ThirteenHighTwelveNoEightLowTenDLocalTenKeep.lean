import Order67ThirteenHighTwelveNoEightLowTenDLocalTenWidth

/-! The local ten retains all three original high spokes of a D probe. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_retains_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hdH : d ∈ H) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 5 ≤ bareContacts G (I \ H) d)
    (hTotal : 8 ≤ bareContacts G I d) : (bareRow G d ∩ H) ⊆ I := by
  have hProfile := rank_twelve_no_eight_low_ten_d_local_ten_width c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hdH hI hLocal hI10 hWidth hRet hTotal
  let B := bareRow G d ∩ H
  let X := (I ∩ H).filter (Bare G d)
  have hB3 : B.card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    change B.card + spokes G H d = bareDegree G d at hc
    omega
  have hXsub : X ⊆ B := by
    intro z hz
    obtain ⟨hzIH, hdz⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdz⟩, (mem_inter.mp hzIH).2⟩
  have hSplit := card_sdiff_add_card_inter (I.filter (Bare G d)) H
  have hLowEq : (I.filter (Bare G d)) \ H = (I \ H).filter (Bare G d) := by ext z; simp; tauto
  have hHighEq : (I.filter (Bare G d)) ∩ H = X := by ext z; simp [X]; tauto
  rw [hLowEq, hHighEq] at hSplit
  change bareContacts G (I \ H) d + X.card = bareContacts G I d at hSplit
  have hX3 : X.card = 3 := by have hc := card_le_card hXsub; omega
  have hEq : X = B := eq_of_subset_of_card_le hXsub (by omega)
  intro z hz
  have hzX : z ∈ X := hEq.symm ▸ hz
  exact (mem_inter.mp (mem_filter.mp hzX).1).1

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_retains_highs
end Erdos151.Order67
