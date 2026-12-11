import Order67ThirteenHighTwelveNoEightLowTenDLocalTenTypes

/-! Every D-low spoke misses the low-ten hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_low_misses_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v d x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p)
    (hdx : Bare G d x) : ¬ Bare G p x := by
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hpd : Bare G p d := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hd)).1).2
  intro hpx
  exact hpd.2 ⟨x, hpx.1.symm, hdx.1.symm⟩

#print axioms rank_twelve_no_eight_low_ten_d_low_misses_hub
end Erdos151.Order67
