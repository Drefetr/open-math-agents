import Order67SixPEdgelessTwoSpokes
import Order67ThirteenHighThirteenPSixSingleEdge
import Order67ThirteenHighSevenPComplete

/-! The original-graph six-hub exclusion and the remaining empty-P branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem six_P_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP6 : (eightTenHighs G H).card = 6) : False := by
  let P := eightTenHighs G H
  have hPc : P.card = 6 := hP6
  have hQ := seven_eleven_empty hG hNo14 hH hLow hSpokes hAlpha
  have conflict (A : Finset (Fin 67)) (hA : A.card ≤ 3) {a b : Fin 67}
      (ha : a ∈ P) (hb : b ∈ P) (haA : a ∈ A) (hbA : b ∈ A) (hab : Bare G a b)
      (hEnds : ∀ x ∈ P, ∀ y ∈ P, Bare G x y → x ∈ A) : False := by
    let R := P \ A
    have hR3 : 3 ≤ R.card := by
      have hPart := card_sdiff_add_card_inter P A
      have hCap := card_le_card (inter_subset_right : P ∩ A ⊆ A)
      change 3 ≤ (P \ A).card
      omega
    exact six_P_edge_and_three_isolates_impossible hG hNo14 hH hLow hSpokes hAlpha hQ hP6
      ha hb hab (R := R) sdiff_subset hR3
      (fun u hu => ⟨fun e => (mem_sdiff.mp hu).2 (e.symm ▸ haA),
        fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hbA)⟩)
      (fun u hu y hy huy => (mem_sdiff.mp hu).2 (hEnds u (mem_sdiff.mp hu).1 y hy huy))
  rcases six_P_internal_bare_edge_classification hG hNo14 hH hLow hSpokes hAlpha hQ hP6 with
    hNone | ⟨a, ha, b, hb, hab, hOnly⟩ | ⟨a, ha, b, hb, c, _, _, hab, _, hOnly⟩
  · exact six_P_edgeless_impossible hG hNo14 hH hLow hSpokes hAlpha hQ hP6 hNone
  · apply conflict {a,b} ((card_insert_le a {b}).trans (by simp)) ha hb (by simp) (by simp) hab
    intro x hx y hy hxy
    rcases hOnly x hx y hy hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · have hCard : ({a,b,c} : Finset (Fin 67)).card ≤ 3 := by
      exact (card_insert_le a {b,c}).trans
        (Nat.add_le_add_right ((card_insert_le b {c}).trans (by simp)) 1)
    apply conflict {a,b,c} hCard ha hb (by simp) (by simp) hab
    intro x hx y hy hxy
    rcases hOnly x hx y hy hxy with ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩ <;> simp

open Classical in
theorem thirteen_high_top_rank_P_empty
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 13) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
    eightTenHighs G H = ∅ := by
  let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _, hLarge⟩)
  rcases thirteen_high_top_rank_hub_counts_after_seven hG hHigh hNo14 hAlpha with hEmpty | hSix
  · exact hEmpty
  · exact (six_P_impossible hG hNo14 hH hLow
      (fun v _ => thirteen_thirteen_spokes_le_eight hG hNo14 hLow v) hAlpha hSix).elim

#check @six_P_impossible
#print axioms six_P_impossible
#print axioms thirteen_high_top_rank_P_empty

end Erdos151.Order67.ThirteenHighThirteen