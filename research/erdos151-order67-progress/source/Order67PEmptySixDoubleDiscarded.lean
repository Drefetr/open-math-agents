import Order67PEmptySixDoubleTerminal
import Order67PEmptySixMixedPurity

/-! Pure roots must meet discarded spokes when their high crossing quota is full. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_pure_meets_discarded_spoke
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {u p x : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hup : Bare G u p)
    (hx : x ∈ H) (hxu : x ≠ u) (hxp : x ≠ p) (hMiss : ¬ G.Adj x p)
    (hPure : ∀ y, G.Adj x y → Bare G x y)
    (hJ : G.IsIndepSet J) (hRem : bareRemainingExcess G H J u = 0)
    (hUse : x ∈ J ∨ (x ∉ J ∧ 2 ≤ bareContacts G (J ∩ H) x)) :
    ∃ y ∈ (lows H).filter (Bare G u) \ J, Bare G x y := by
  let C := (lows H).filter (Bare G u)
  let M := H.filter fun w => w ≠ u ∧ ∀ y ∈ C, ¬ G.Adj w y
  have hpM : p ∈ M := mem_filter.mpr ⟨hp,hup.1.ne.symm,fun y hy hpy =>
    (mem_filter.mp hy).2.2 ⟨p,hup.1.symm,hpy⟩⟩
  have hClique := noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  obtain ⟨y,hyC,hxy⟩ : ∃ y ∈ C, G.Adj x y := by
    by_contra! hn
    exact hMiss (hClique x (mem_filter.mpr ⟨hx,hxu,hn⟩) p hpM hxp)
  have hxyB := hPure y hxy
  refine ⟨y,mem_sdiff.mpr ⟨hyC,?_⟩,hxyB⟩
  intro hyJ
  rcases hUse with hxJ | ⟨hxJ,hq⟩
  · exact hJ hxJ hyJ hxy.ne hxy
  have hCap := sum_bareContacts_retained_le_shortage_add_remaining_excess (I := J) (H := H)
    (M := {x}) (m := u) hJ (singleton_subset_iff.mpr hx)
  rw [erase_eq_of_notMem (by simp [hxu.symm]),sum_singleton,hRem,add_zero] at hCap
  have hXJ : ({x} : Finset (Fin 67)) \ J = {x} := by
    ext z
    simp only [mem_sdiff,mem_singleton]
    exact ⟨And.left,fun he => ⟨he,he.symm ▸ hxJ⟩⟩
  rw [hXJ,erase_eq_of_notMem (by simp [hxu.symm]),sum_singleton] at hCap
  have hY : y ∈ bareRetainedLows G H J u := by
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ,(mem_sdiff.mp (mem_filter.mp hyC).1).2⟩,
      (mem_filter.mp hyC).2⟩
  have hPos : 0 < bareContacts G (bareRetainedLows G H J u) x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hY,hxyB⟩⟩
  omega

#print axioms noP_six_pure_meets_discarded_spoke
end Erdos151.Order67.ThirteenHighThirteen