import Order67ThirteenHighTwelveEndpointRawOmittedSetFloor

/-! An actual bare-nine endpoint cannot omit both well-contacted hubs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_two_omitted_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12)
    (e : Endpoint G H (bareRow G u)) (hu : u ∈ H)
    (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hA2 : A.card = 2) (huA : u ∉ A) (hAOut : ∀ x ∈ A, x ∉ e.J)
    {t c k : ℕ} (ht : t ≤ 5) (hc : c ≤ 2) (hk : k ≤ 2)
    (hWidth : t+c+k ≤ e.width)
    (hContact : ∀ x ∈ A, t ≤ e.totalContacts x)
    (hCap : e.raw ≤ 5*e.J.card + 4*t + 4*c + 3*k) : False := by
  obtain ⟨hSize,hGrowth,hKeep,hTotal⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hr : 0 < e.retainedLow u := by omega
  have huOut : u ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  have hQ : ∀ x ∈ insert u A, x ∉ e.J := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact huOut
    · exact hAOut x hx
  have hRaw := endpoint_raw_omitted_set_floor ctx e hQ
  rw [sum_insert huA] at hRaw
  change e.floor + ((e.totalContacts u - 2) + (∑ x ∈ A, (bareContacts G e.J x - 2))) ≤ e.raw at hRaw
  have hEach (x : Fin 67) (hx : x ∈ A) : t-2 ≤ bareContacts G e.J x - 2 := by
    have hh := hContact x hx
    change t ≤ bareContacts G e.J x at hh
    omega
  have hHub := sum_le_sum hEach
  simp only [sum_const,smul_eq_mul] at hHub
  rw [hA2] at hHub
  have hFloor := e.floor_cases (by omega) ha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms bare_nine_two_omitted_hubs_impossible
end Erdos151.Order67.AfterIsolation
