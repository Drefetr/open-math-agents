import Order67ThirteenHighTwelveNoPTenMixedOtherLeavesRound4
import Order67ThirteenHighTwelveNoPTenMixedHighMeetsDiscardedRound4
/-! The other two centers and four leaves meet the three discarded spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_other_stars_discarded_full_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun q => U.filter (Bare G q)
    let L := X.biUnion F
    let C := (lows H).filter (Bare G u)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ J ∩ X = {p} ∧
      (J ∩ U).card = 6 ∧ (C \ J).card = 3 ∧
      L \ F p ⊆ J ∩ U ∧
      (∀ y, y ∉ J → y ≠ u → bareContacts G J y ≤ 2) ∧
      (∀ q ∈ X.erase p, ∃ l ∈ C \ J, Bare G q l) ∧
      (∀ t ∈ L \ F p, ∃ l ∈ C \ J, Bare G t l) := by
  intro U X F L C
  have hCenters := rank_twelve_no_p_ten_mixed_center_two_leaves_round4 ctx hH hAlpha hP h10
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨ huH,hu8⟩
  obtain ⟨ J,hJ,hJ12,hJX,hJ6,hRet,hSel,hNoEx,hLow⟩ :=
    rank_twelve_no_p_ten_mixed_terminal_other_leaves_round4 ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  have hpJX : p ∈ J ∩ X := hJX.symm ▸ mem_singleton_self p
  have hpJ := (mem_inter.mp hpJX).1
  have hC8 : C.card = 8 := hu8
  have hCint : C ∩ J = (J \ H).filter (Bare G u) := by
    ext l
    simp [C,lows,and_left_comm,and_comm,and_assoc]
  have hD3 : (C \ J).card = 3 := by
    have hh := card_sdiff_add_card_inter C J
    rw [hCint] at hh
    change (C \ J).card + bareContacts G (J \ H) u = C.card at hh
    omega
  have hCenter (q : Fin 67) (hq : q ∈ X.erase p) : ∃ l ∈ C \ J, Bare G q l := by
    have hqp := (mem_erase.mp hq).1
    have hqX := (mem_erase.mp hq).2
    have hqH := (mem_sdiff.mp hqX).1
    have hqJ : q ∉ J := by
      intro hqJ
      have hh : q ∈ J ∩ X := mem_inter.mpr ⟨ hqJ,hqX⟩
      rw [hJX] at hh
      exact hqp (mem_singleton.mp hh)
    have hqu : q ≠ u := by intro he; subst q; exact (mem_sdiff.mp hqX).2 huU
    have hpq : p ≠ q := Ne.symm hqp
    have hNoAdj : ¬ G.Adj p q := fun h => hCenters.1 hpX hqX hpq h
    have hFsub : F q ⊆ L \ F p := by
      intro t ht
      have htL : t ∈ L := mem_biUnion.mpr ⟨ q,hqX,ht⟩
      have htNot : t ∉ F p := by
        intro htp
        exact Finset.disjoint_left.mp (hSix.2.2.2 q hqX p hpX hqp) ht htp
      exact mem_sdiff.mpr ⟨ htL,htNot⟩
    have hCrossSub : F q ⊆ (J ∩ H).filter (Bare G q) := by
      intro t ht
      have htJ := (mem_inter.mp (hSel (hFsub ht))).1
      have htH := (mem_filter.mp (mem_filter.mp ht).1).1
      exact mem_filter.mpr ⟨ mem_inter.mpr ⟨ htJ,htH⟩,(mem_filter.mp ht).2⟩
    have hh := card_le_card hCrossSub
    have hF2 := hSix.2.2.1 q hqX
    change (F q).card = 2 at hF2
    change (F q).card ≤ bareContacts G (J ∩ H) q at hh
    have h2 : 2 ≤ bareContacts G (J ∩ H) q := by omega
    exact rank_twelve_no_p_ten_mixed_high_meets_discarded_round4 ctx hH hAlpha hP h10
      huH hu8 hpH hup hqH hpq hNoAdj hJ hNoEx (Or.inr ⟨ hqJ,hqu,h2⟩)
  have hLeaf (t : Fin 67) (ht : t ∈ L \ F p) : ∃ l ∈ C \ J, Bare G t l := by
    have htJU := hSel ht
    have htJ := (mem_inter.mp htJU).1
    have htH := (mem_filter.mp (mem_inter.mp htJU).2).1
    have hpt : p ≠ t := by intro he; subst t; exact (mem_sdiff.mp hpX).2 (mem_inter.mp htJU).2
    have hNoAdj : ¬ G.Adj p t := fun h => hJ hpJ htJ hpt h
    exact rank_twelve_no_p_ten_mixed_high_meets_discarded_round4 ctx hH hAlpha hP h10
      huH hu8 hpH hup htH hpt hNoAdj hJ hNoEx (Or.inl htJ)
  exact ⟨ J,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hCenter,hLeaf⟩
#print axioms rank_twelve_no_p_ten_mixed_other_stars_discarded_full_round4
end Erdos151.Order67
