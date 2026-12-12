import Order67FiveMarkedRanksTenFiveFinish
import Order67FiveMarkedRanksBudget

/-! One (9,7) center forces the same type at every nonhub under five isolated hubs. -/

namespace Erdos151.Order67.FiveMarkedRanks

open ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem five_isolated_nine_seven_propagates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9) :
    let U := H.filter fun y => spokes G H y = 8
    ∀ x ∈ H \ U, bareDegree G x = 9 ∧ spokes G H x = 7 := by
  intro U
  let X := H \ U
  have hX8 : X.card = 8 := by
    change (H \ U).card = 8
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 5 from hCount]
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hbz,haz⟩ => h.2 ⟨z,haz,hbz⟩⟩
  have hLocal (v : Fin 67) (hv : v ∈ H) (hv7 : spokes G H v = 7) (hv9 : bareDegree G v = 9) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∉ J ∧ bareRow G v ∩ H ⊆ J ∧
        (∀ y ∉ J, y ≠ v → bareContacts G J y ≤ 2) ∧ (J ∩ X).card = 4 ∧
        ∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7 := by
    obtain ⟨J,hJ,hvJ,hKeep,hEx,h | h⟩ :=
      five_isolated_nine_seven_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hv hv7 hv9
    · exact ⟨J,hJ,hvJ,hKeep,hEx,h.1,h.2⟩
    · obtain ⟨_,x,hx,hx10,hx5,_⟩ := h
      exact (five_isolated_no_ten_five hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
        (mem_sdiff.mp (mem_inter.mp hx).2).1 hx5 hx10).elim
  obtain ⟨J,hJ,huJ,hKeep,hEx,hT4,hSelected⟩ := hLocal u hu hu7 hu9
  let T := J ∩ X
  let O := X \ J
  have hTc : T.card = 4 := hT4
  have hO4 : O.card = 4 := by
    have hh := card_sdiff_add_card_inter X J
    rw [inter_comm X J,hT4,hX8] at hh
    change O.card + 4 = 8 at hh
    omega
  have hExact (x : Fin 67) (hx : x ∈ T) : bareContacts G O x = 2 := by
    obtain ⟨hx9,hx7⟩ := hSelected x hx
    have hOH : O ⊆ H := sdiff_subset.trans sdiff_subset
    have he : O.filter (Bare G x) = H.filter (Bare G x) := by
      apply Subset.antisymm (filter_subset_filter _ hOH)
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyU : y ∉ U := fun h => hIso y hyH (mem_filter.mp h).2 x
        (mem_sdiff.mp (mem_inter.mp hx).2).1 hxy.1.symm
      have hyJ : y ∉ J := fun h => hJ (mem_inter.mp hx).1 h hxy.1.ne hxy.1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,hyU⟩,hyJ⟩,hxy⟩
    change (O.filter (Bare G x)).card = 2
    rw [he]
    change bareContacts G H x = 2
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
    omega
  have hCap (y : Fin 67) (hy : y ∈ O) : bareContacts G T y ≤ 2 := by
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    by_cases hyu : y = u
    · subst y
      have hh : bareContacts G T u ≤ bareContacts G H u :=
        card_le_card (filter_subset_filter _ (inter_subset_right.trans sdiff_subset))
      obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) u
      omega
    · exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (hEx y hyJ hyu)
  have hMass : 8 = ∑ y ∈ O, bareContacts G T y := by
    have hh := sum_congr (s₁ := T) rfl hExact
    rw [sum_const,smul_eq_mul,hTc,sum_bareContacts_comm T O] at hh
    exact hh.symm
  have hAll (y : Fin 67) (hy : y ∈ O) : bareContacts G T y = 2 := by
    have hh := (sum_eq_sum_iff_of_le hCap).mp (show (∑ x ∈ O, bareContacts G T x) =
        ∑ _x ∈ O, 2 by rw [← hMass,sum_const,smul_eq_mul,hO4])
    exact hh y hy
  intro x hx
  by_cases hxJ : x ∈ J
  · exact hSelected x (mem_inter.mpr ⟨hxJ,hx⟩)
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hx,hxJ⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G T x by rw [hAll x hxO]; decide)
  obtain ⟨hyT,hxy⟩ := mem_filter.mp hy
  obtain ⟨hy9,hy7⟩ := hSelected y hyT
  have hxH := (mem_sdiff.mp hx).1
  obtain ⟨K,_,_,hRet,_,_,hKg⟩ := hLocal y (mem_sdiff.mp (mem_inter.mp hyT).2).1 hy7 hy9
  have hxK : x ∈ K := hRet (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm hxy⟩,hxH⟩)
  exact hKg x (mem_inter.mpr ⟨hxK,hx⟩)

#print axioms five_isolated_nine_seven_propagates
end Erdos151.Order67.FiveMarkedRanks
