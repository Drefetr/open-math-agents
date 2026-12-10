import Order67ThirteenHighThirteenPSevenPathEndpoints

/-!
# What a twin terminal selects from `P`

Every terminal at an isolate of the path-three configuration is of the second
kind: it omits the centre `v`, keeps both endpoints, and — because the other
two isolates of its twin group are omitted — selects exactly the two endpoints
together with the two isolates of the opposite twin group.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
variable {a b v : Fin 67}

open Classical in
/-- A terminal at an isolate selects exactly the two endpoints and the two
isolates of the opposite twin group. -/
theorem path_twin_terminal_P_set
    (C : PathThreeConfig G H a b v)
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    {u j k l : Fin 67}
    (hS_eq : pathIsolates G H a b v = {u, j, k, l})
    (hjf : H.filter (Bare G j) = H.filter (Bare G u))
    (hkl : k ≠ l)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    v ∉ Iu ∧ Iu ∩ eightTenHighs G H = {a, b, k, l} := by
  classical
  have huS : u ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hkS : k ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have hlS : l ∈ pathIsolates G H a b v := by rw [hS_eq]; simp
  have huP : u ∈ eightTenHighs G H := pathIsolates_subset a b v huS
  have hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w := pathIsolates_iso C huS
  obtain ⟨hua, hub, huv⟩ := pathIsolates_not_mem (G := G) (H := H) huS
  obtain ⟨hka, hkb, hkv⟩ := pathIsolates_not_mem (G := G) (H := H) hkS
  obtain ⟨hla, hlb, hlv⟩ := pathIsolates_not_mem (G := G) (H := H) hlS
  have hvN : v ∉ Iu := by
    intro hv
    exact path_first_kind_impossible C hG hNo14 hH hLow hSpokes hAlpha hQ hp7 huS T hv
  obtain ⟨-, haI, hbI, hcardS2⟩ :=
    (path_isolate_dichotomy C hG hNo14 hH hLow hSpokes hAlpha hQ
      huP hua huv hub hIsoU T).resolve_left (fun h => hvN h.1)
  have huNotI : u ∉ Iu := eightTen_hub_not_mem T
  have hjNotI : j ∉ Iu := by
    intro hjI
    exact path_selected_self_disjoint huP hIsoU T hjI hjf
  -- the selected isolates are exactly `k,l`
  have hIuS : Iu ∩ pathIsolates G H a b v = {k, l} := by
    have hsub : Iu ∩ pathIsolates G H a b v ⊆ ({k, l} : Finset (Fin 67)) := by
      intro x hx
      obtain ⟨hxI, hxS⟩ := mem_inter.mp hx
      rw [hS_eq] at hxS
      simp only [mem_insert, mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl
      · exact absurd hxI huNotI
      · exact absurd hxI hjNotI
      · simp
      · simp
    exact eq_of_subset_of_card_le hsub (by rw [hcardS2, card_pair hkl])
  -- the selected `P` are the endpoints plus `k,l`
  have hsubP : Iu ∩ eightTenHighs G H ⊆ ({a, b, k, l} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxI, hxP⟩ := mem_inter.mp hx
    have hxU : x ∈ pathIsolates G H a b v ∪ {a, b, v} := by
      rw [← path_P_eq_union C]
      exact hxP
    rcases mem_union.mp hxU with hxS | hxABV
    · have hxIS : x ∈ Iu ∩ pathIsolates G H a b v := mem_inter.mpr ⟨hxI, hxS⟩
      rw [hIuS] at hxIS
      rcases mem_insert.mp hxIS with h | h
      · rw [h]; simp
      · rw [mem_singleton.mp h]; simp
    · rcases mem_insert.mp hxABV with h | hxBV
      · rw [h]; simp
      · rcases mem_insert.mp hxBV with h | hxV
        · rw [h]; simp
        · rw [mem_singleton.mp hxV] at hxI
          exact absurd hxI hvN
  have hP4 : (Iu ∩ eightTenHighs G H).card = 4 :=
    (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIsoU T).2.2
  have hcard4 : ({a, b, k, l} : Finset (Fin 67)).card = 4 := by
    rw [show ({a, b, k, l} : Finset (Fin 67)) = insert a (insert b (insert k {l})) from rfl,
      card_insert_of_notMem (by simp [C.ab, hka.symm, hla.symm]),
      card_insert_of_notMem (by simp [hkb.symm, hlb.symm]),
      card_insert_of_notMem (by simp [hkl]),
      card_singleton]
  refine ⟨hvN, eq_of_subset_of_card_le hsubP ?_⟩
  rw [hP4, hcard4]

#print axioms path_twin_terminal_P_set

end Erdos151.Order67.ThirteenHighThirteen
