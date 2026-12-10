import Order67ThirteenHighThirteenPSixEdgeless

/-! Exterior neighbors of twin hubs in the edgeless six-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem six_P_edgeless_exterior_is_R
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) (hP6 : (eightTenHighs G H).card = 6)
    (hEdgeless : ∀ a ∈ eightTenHighs G H, ∀ b ∈ eightTenHighs G H, ¬ Bare G a b)
    {u z : Fin 67} (hu : u ∈ eightTenHighs G H) (hz : z ∈ H.filter (Bare G u)) :
    IsRHigh G H z := by
  obtain ⟨q, hq, hqu, hTwin, _⟩ :=
    P_six_edgeless_twin_pair_structure hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hEdgeless hu
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩
  obtain ⟨I, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  have hIso := hEdgeless u hu
  have hExt := (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ hu hIso T).1
  obtain ⟨⟨a, b, hEq, _, hProfile⟩, _⟩ :=
    isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ hu hIso T
  have hMem : z = a ∨ z = b := by
    rw [← hExt, hEq] at hz
    simpa only [mem_insert, mem_singleton] using hz
  have hNotZ' (x : Fin 67) (hx : x ∈ H.filter (Bare G u)) : ¬ IsZHigh G H x := by
    have hqx : Bare G q x := (mem_filter.mp (hTwin.symm ▸ hx)).2
    have hux : Bare G u x := (mem_filter.mp hx).2
    have hSub : ({q,u} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp hq).1, hRev hqx⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu).1, hRev hux⟩
    have hCard : 2 ≤ bareContacts G H x := by
      simpa [hqu, bareContacts] using card_le_card hSub
    rintro ⟨hb, hs⟩
    have hSplit := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    omega
  have ha : a ∈ H.filter (Bare G u) := by rw [← hExt, hEq]; simp
  have hb : b ∈ H.filter (Bare G u) := by rw [← hExt, hEq]; simp
  rcases hProfile with ⟨haR, hbR⟩ | ⟨_, hbZ⟩ | ⟨haZ, _⟩
  · rcases hMem with rfl | rfl
    · exact haR
    · exact hbR
  · exact False.elim (hNotZ' b hb hbZ)
  · exact False.elim (hNotZ' a ha haZ)

#print axioms six_P_edgeless_exterior_is_R

end Erdos151.Order67.ThirteenHighThirteen