import Order67ThirteenHighTwelveEndpointRawOmittedHighSetLowFloor

/-! A ten-grade root with five old high spokes forces the width-nine profile. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_ten_root_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G x)) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx5 : spokes G H x = 5) (hx10 : bareDegree G x = 10)
    (hxy : x ≠ y) (hyOut : y ∉ e.J)
    {t c k : ℕ} (ht : t ≤ 5) (hc : c ≤ 2) (hk : k ≤ 2)
    (hRet : 5 ≤ t + e.steps) (hWidth : e.width = t+c+k)
    (hYContact : t ≤ e.totalContacts y)
    (hCap : e.raw ≤ 5*e.J.card + 4*t + 4*c + 3*k) :
    e.J.card = 12 ∧ e.width = 9 ∧ t = 5 ∧ c = 2 ∧ k = 2 ∧ e.lowExcess ≤ 1 ∧ 93 ≤ e.raw := by
  obtain ⟨hSize,hGrowth,hKeep,hTotal⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hr : 0 < e.retainedLow x := by omega
  have hxOut : x ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  have hQ : ({x,y} : Finset (Fin 67)) ⊆ H :=
    insert_subset hxH (singleton_subset_iff.mpr hyH)
  have hOut : ∀ z ∈ ({x,y} : Finset (Fin 67)), z ∉ e.J := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hRaw := endpoint_raw_omitted_high_set_low_floor ctx e hQ hOut
  have hnot : x ∉ ({y} : Finset (Fin 67)) := by simpa using hxy
  rw [sum_insert hnot,sum_singleton] at hRaw
  change e.floor + ((e.totalContacts x - 2) + (e.totalContacts y - 2)) + e.lowExcess ≤ e.raw at hRaw
  have hFloor := e.floor_cases (by omega) ha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms two_hub_ten_root_terminal_profile
end Erdos151.Order67.AfterIsolation
