import Order67ThirteenHighTwelveNoPEightMixedTwoColumnBudget

/-! A three-spoke discard covering four selected leaves has a low with two leaf contacts. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem four_selected_leaves_force_low_pair {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {x p : Fin 67}
    (K : EightMixedProbe G H x p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hxH : x ∈ H) (hx8 : spokes G H x = 8) (hpH : p ∈ H) (hxp : Bare G x p)
    (hA4 : A.card = 4) (hAp : p ∉ A) (hAH : A ⊆ H)
    (hAPure : ∀ y ∈ A, PureAt G y) (hSel : A ⊆ K.anchors) :
    ∃ l ∈ ((lows H).filter (Bare G x)) \ K.anchors, 2 ≤ bareContacts G A l := by
  let C := (lows H).filter (Bare G x)
  let D := C \ K.anchors
  have hD3 : D.card = 3 := by
    have h := card_sdiff_add_card_inter C K.anchors
    have hInter : C ∩ K.anchors = (K.anchors \ H).filter (Bare G x) := by
      ext l
      simp [C,lows]
      tauto
    rw [hInter,show C.card = 8 from hx8] at h
    change D.card + bareContacts G (K.anchors \ H) x = 8 at h
    have hRet := K.retained
    omega
  have hMeet (y : Fin 67) (hy : y ∈ A) : 1 ≤ bareContacts G D y := by
    have hyJ := hSel hy
    have hyp : y ≠ p := fun h => hAp (h ▸ hy)
    have hMiss : ¬ G.Adj p y := fun h => K.indep K.center_selected hyJ hyp.symm h
    obtain ⟨l,hl,hyl⟩ : ∃ l ∈ C, G.Adj y l := by
      by_contra! hn
      have hClique := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP hxH hx8
      have hpM : p ∈ H.filter (fun t => ∀ l ∈ C, ¬ G.Adj t l) :=
        mem_filter.mpr ⟨hpH,fun l hl h => hxp.2 ⟨l,(mem_filter.mp hl).2.1.symm,h.symm⟩⟩
      have hyM : y ∈ H.filter (fun t => ∀ l ∈ C, ¬ G.Adj t l) := mem_filter.mpr ⟨hAH hy,hn⟩
      exact hMiss (hClique hpM hyM hyp.symm)
    have hlD : l ∈ D := mem_sdiff.mpr ⟨hl,fun h => K.indep hyJ h hyl.ne hyl⟩
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hlD,hAPure y hy l hyl⟩⟩
  by_contra! h
  have hLow (l : Fin 67) (hl : l ∈ D) : bareContacts G A l ≤ 1 := Nat.le_of_lt_succ (h l hl)
  have h1 := sum_le_sum (f := fun _ => 1) hMeet
  have h2 := sum_le_sum (g := fun _ => 1) hLow
  rw [sum_const,smul_eq_mul,hA4] at h1
  rw [sum_const,smul_eq_mul,hD3] at h2
  rw [sum_bareContacts_comm A D] at h1
  omega

open Classical in
theorem four_selected_leaves_impossible {G : SimpleGraph (Fin 67)} {H A J : Finset (Fin 67)} {x p : Fin 67}
    (K : EightMixedProbe G H x p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hxH : x ∈ H) (hx8 : spokes G H x = 8) (hpH : p ∈ H) (hxp : Bare G x p)
    (hA4 : A.card = 4) (hAx : x ∉ A) (hAp : p ∉ A) (hAH : A ⊆ H)
    (hAPure : ∀ y ∈ A, PureAt G y) (hSel : A ⊆ K.anchors)
    (hxJ : x ∈ J) (hAJ : A ⊆ J) (hCap : ∀ l ∉ H, bareContacts G J l ≤ 2) : False := by
  obtain ⟨l,hl,hl2⟩ := K.four_selected_leaves_force_low_pair ctx hH hAlpha hP hxH hx8 hpH hxp hA4 hAp hAH hAPure hSel
  obtain ⟨hlLow,hxl⟩ := mem_filter.mp (mem_sdiff.mp hl).1
  have hSub : insert x (A.filter (Bare G l)) ⊆ J.filter (Bare G l) :=
    insert_subset (mem_filter.mpr ⟨hxJ,flipBare hxl⟩) (filter_subset_filter _ hAJ)
  have h := card_le_card hSub
  rw [card_insert_of_notMem (fun he => hAx (mem_filter.mp he).1)] at h
  change bareContacts G A l + 1 ≤ bareContacts G J l at h
  have hc := hCap l (mem_sdiff.mp hlLow).2
  omega

#print axioms four_selected_leaves_impossible
#print axioms four_selected_leaves_force_low_pair
end Erdos151.Order67.EightMixedProbe
