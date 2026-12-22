import Order67ThirteenHighTopRankReduction
import Order67SevenPSelectedIsolateAudit
import Order67ThirteenHighEightTenDomination
import Order67ThirteenHighSevenPSelectedIsolate
import Order67ThirteenHighThirteenPSevenFloor
import Order67ThirteenHighThirteenPSevenNoEdges
import Order67ThirteenHighThirteenPSevenOmittedLowExcess

/-! The seven (10,8) hub exclusion by comparing terminals at selected isolates. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem seven_P_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hp7 : (eightTenHighs G H).card = 7) : False := by
  let P := eightTenHighs G H
  have hQ := seven_eleven_empty hG hNo14 hH hLow hSpokes hAlpha
  have hF := P_seven_F_ge_38_unconditional_direct hG hNo14 hH hLow hSpokes hAlpha hQ hp7
  obtain ⟨I, hI0⟩ := G.exists_isNIndepSet_indepNum
  have hI : G.IsIndepSet I := hI0.isIndepSet
  have hI13 : I.card = 13 := hI0.card_eq.trans hAlpha
  let S := I ∩ P
  have hFive := P_seven_selected_ge_five hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hF hI hI13
  have hCap (y : Fin 67) (hyH : y ∉ H) (hyI : y ∉ I) : bareContacts G I y ≤ 2 :=
    P_seven_step_two_low_outsider_contacts_le_two hG hNo14 hH hLow hSpokes hAlpha
      hQ hp7 hF hI hI13 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hyI⟩, hyH⟩)
  let N (x : Fin 67) := H.filter (Bare G x)
  let D (u : Fin 67) := S.filter fun x => x ≠ u ∧ Disjoint (N u) (N x)
  have hTerminal (u : Fin 67) (hu : u ∈ S) (hIso : ∀ v ∈ P, ¬ Bare G u v) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ P \ S ⊆ J ∧
        (D u).card = 2 ∧ ∀ x ∈ D u, ∀ v ∈ P, ¬ Bare G x v := by
    obtain ⟨J, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le
      (mem_inter.mp hu).2
    obtain ⟨_, hD2, _, hSub, hIsoD⟩ := selected_isolate_terminal_equality
      hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hI (mem_inter.mp hu).1
      (mem_inter.mp hu).2 hIso hFive hCap T
    exact ⟨J, T.independent, hSub.trans inter_subset_left, hD2, hIsoD⟩
  obtain ⟨u, hu, huIso⟩ := seven_P_has_selected_bare_isolate hI hp7 hFive
  obtain ⟨J, hJ, hJSub, hDu2, hDuIso⟩ := hTerminal u hu huIso
  have hDuNe : (D u).Nonempty := card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hDuNe
  obtain ⟨hvS, _, huv⟩ := mem_filter.mp hv
  have hvIso := hDuIso v hv
  obtain ⟨_, _, _, _, hDvIso⟩ := hTerminal v hvS hvIso
  have hExt (z : Fin 67) (hz : ∀ w ∈ P, ¬ Bare G z w) : Disjoint (N z) P :=
    disjoint_left.mpr fun w hwN hwP => hz w hwP (mem_filter.mp hwN).2
  have hAllIso (x : Fin 67) (hx : x ∈ S) : ∀ y ∈ P, ¬ Bare G x y := by
    by_cases hxu : x = u
    · simpa [hxu] using huIso
    by_cases hxv : x = v
    · simpa [hxv] using hvIso
    by_cases hdU : Disjoint (N u) (N x)
    · exact hDuIso x (mem_filter.mpr ⟨hx, hxu, hdU⟩)
    by_cases hdV : Disjoint (N v) (N x)
    · exact hDvIso x (mem_filter.mpr ⟨hx, hxv, hdV⟩)
    exact bare_isolate_of_meeting_disjoint_exterior_pairs (mem_inter.mp hx).2
      huv (hExt u huIso) (hExt v hvIso) hdU hdV
  apply P_seven_no_edges_impossible_direct hG hNo14 hH hLow hSpokes hAlpha hp7
  intro a ha b hb hab
  by_cases haS : a ∈ S
  · exact hAllIso a haS b hb (eight_ten_pure_direct hG hNo14 hH hLow hSpokes hAlpha.le ha b hab)
  by_cases hbS : b ∈ S
  · exact hAllIso b hbS a ha (eight_ten_pure_direct hG hNo14 hH hLow hSpokes hAlpha.le hb a hab.symm)
  exact hJ (hJSub (mem_sdiff.mpr ⟨ha, haS⟩)) (hJSub (mem_sdiff.mpr ⟨hb, hbS⟩))
    (G.ne_of_adj hab) hab

open Classical in
theorem thirteen_high_top_rank_hub_counts_after_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 13) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
    eightTenHighs G H = ∅ ∨ (eightTenHighs G H).card = 6 := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  change eightTenHighs G H = ∅ ∨ (eightTenHighs G H).card = 6
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  rcases (thirteen_high_top_rank_hub_counts hG hHigh hNo14 hAlpha).2 with h0 | h6 | h7
  · exact Or.inl h0
  · exact Or.inr h6
  · exact False.elim (seven_P_impossible hG hNo14 hH hLow
      (fun v _ => thirteen_thirteen_spokes_le_eight hG hNo14 hLow v) hAlpha h7)

#check @seven_P_impossible
#print axioms thirteen_high_top_rank_hub_counts_after_seven
#print axioms seven_P_impossible

end Erdos151.Order67.ThirteenHighThirteen