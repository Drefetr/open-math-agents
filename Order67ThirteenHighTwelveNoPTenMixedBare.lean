import Order67ThirteenHighTwelveNoPTenMixedProbe

/-! The saturated mixed probes force the mixed ordinary edges to be bare. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_two_crossings_has_selected_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v x : Fin 67}
    (hX : J ∩ (H \ H.filter (fun y => spokes G H y = 8)) = {v})
    (hTwo : 2 ≤ bareContacts G (J ∩ H) x) :
    ∃ y ∈ J ∩ H.filter (fun y => spokes G H y = 8), Bare G x y := by
  let U := H.filter (fun y => spokes G H y = 8)
  by_contra! hn
  have hSub : (J ∩ H).filter (Bare G x) ⊆ {v} := by
    intro y hy
    obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyS
    have hyU : y ∉ U := fun h => hn y (mem_inter.mpr ⟨hyJ,h⟩) hxy
    have hyX : y ∈ J ∩ (H \ U) := mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,hyU⟩⟩
    change J ∩ (H \ U) = {v} at hX
    exact hX ▸ hyX
  have h := card_le_card hSub
  rw [card_singleton] at h
  change bareContacts G (J ∩ H) x ≤ 1 at h
  omega

open Classical in
theorem rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (huv : G.Adj u v) (hn : ¬ Bare G u v) : bareContacts G H u = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro x hx hux
  have he := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hu hu8 hx hv hux huv
  exact hn (he ▸ hux)

open Classical in
theorem rank_twelve_no_p_ten_mixed_bare_excludes_nonbare
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p y z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hp : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hy : y ∈ H) (hy8 : spokes G H y = 8) (hyp : Bare G y p)
    (hz : z ∈ H) (hz8 : spokes G H z = 8) (hzp : G.Adj z p) : Bare G z p := by
  by_contra hn
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  obtain ⟨J,hJ,_,_,hX,_,_,_,hCols⟩ :=
    rank_twelve_no_p_ten_mixed_probe ctx hH hAlpha hP h10 hy hy8 hp hp8 hyp.1
  have hpJX : p ∈ J ∩ X := (show J ∩ X = {p} from hX).symm ▸ mem_singleton_self p
  have hzJ : z ∉ J := fun h => hJ h (mem_inter.mp hpJX).1 hzp.ne hzp
  have hzy : z ≠ y := fun he => hn (he.symm ▸ hyp)
  have h := hCols z (mem_erase.mpr ⟨hzy,mem_sdiff.mpr ⟨hz,hzJ⟩⟩)
  have hzU : z ∈ U := mem_filter.mpr ⟨hz,hz8⟩
  change (if z ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) z at h
  rw [if_pos hzU] at h
  have hZero := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP hz hz8 hp hzp hn
  have hCap := card_le_card (filter_subset_filter (Bare G z) (show J ∩ H ⊆ H from inter_subset_right))
  change bareContacts G (J ∩ H) z ≤ bareContacts G H z at hCap
  omega

open Classical in
theorem rank_twelve_no_p_ten_mixed_bare
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (huv : G.Adj u v) : Bare G u v := by
  by_contra hn
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  obtain ⟨w,hwu,hwv⟩ : ∃ w, G.Adj w u ∧ G.Adj w v :=
    not_not.mp (fun h => hn ⟨huv,h⟩)
  have hwH : w ∈ H := by
    by_contra hw
    have h := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hu8 hw hwu.symm
    exact h.2 ⟨v,huv.symm,hwv.symm⟩
  obtain ⟨J,hJ,_,_,hX,_,_,_,hCols⟩ :=
    rank_twelve_no_p_ten_mixed_probe ctx hH hAlpha hP h10 hu hu8 hv hv8 huv
  have hvJX : v ∈ J ∩ X := (show J ∩ X = {v} from hX).symm ▸ mem_singleton_self v
  have hwJ : w ∉ J := fun h => hJ h (mem_inter.mp hvJX).1 hwv.ne hwv
  have h := hCols w (mem_erase.mpr ⟨hwu.ne,mem_sdiff.mpr ⟨hwH,hwJ⟩⟩)
  change (if w ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) w at h
  by_cases hw8 : spokes G H w = 8
  · have hwU : w ∈ U := mem_filter.mpr ⟨hwH,hw8⟩
    rw [if_pos hwU] at h
    have hNonbare : ¬ Bare G w u := fun hb => hb.2 ⟨v,hwv.symm,huv.symm⟩
    have hwZero := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP hwH hw8 hu hwu hNonbare
    have hCap := card_le_card (filter_subset_filter (Bare G w) (show J ∩ H ⊆ H from inter_subset_right))
    change bareContacts G (J ∩ H) w ≤ bareContacts G H w at hCap
    omega
  · have hwU : w ∉ U := fun h => hw8 (mem_filter.mp h).2
    rw [if_neg hwU] at h
    obtain ⟨y,hy,hwy⟩ := rank_twelve_two_crossings_has_selected_eight hX h
    obtain ⟨hyH,hy8⟩ := mem_filter.mp (mem_inter.mp hy).2
    have huW := rank_twelve_no_p_ten_mixed_bare_excludes_nonbare ctx hH hAlpha hP h10 hwH hw8 hyH hy8
      (flipBare hwy) hu hu8 hwu.symm
    exact huW.2 ⟨v,huv.symm,hwv.symm⟩

#print axioms rank_twelve_no_p_ten_mixed_bare
end Erdos151.Order67
