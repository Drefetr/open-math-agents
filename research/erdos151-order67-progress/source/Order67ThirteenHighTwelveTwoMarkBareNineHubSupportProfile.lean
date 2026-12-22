import Order67ThirteenHighTwelveLocalEndpoint

/-! The hub-selected support has one forced physical terminal profile. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_hub_support_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G u)) (hu : u ∈ H)
    (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    {a c k : ℕ} (ha2 : a ≤ 2) (hc2 : c ≤ 2) (hk2 : k ≤ 2)
    (hWidth : e.width = a+c+k)
    (hCap : e.raw ≤ 5*e.J.card + 5*a + 4*c + 3*k) :
    e.J.card = 11 ∧ e.width = 6 ∧ a = 2 ∧ c = 2 ∧ k = 2 ∧
      e.raw = 79 ∧ e.lowExcess = 0 := by
  obtain ⟨hSize,hGrowth,hKeep,hTotal⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hr : 0 < e.retainedLow u := by omega
  have hout : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  have hRoot := e.raw_root_floor ctx hu hout
  have hFloor := e.floor_cases (by omega) ha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms bare_nine_hub_support_terminal_profile
end Erdos151.Order67.AfterIsolation
