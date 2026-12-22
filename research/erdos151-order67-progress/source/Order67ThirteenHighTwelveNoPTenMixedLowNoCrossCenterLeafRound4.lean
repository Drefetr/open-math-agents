import Order67ThirteenHighTwelveNoPTenMixedOtherLeavesRound4
/-! A low cannot meet a leaf, another center, and the third star's leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_low_no_cross_center_leaf_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r u t l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8)
    (hrH : r ∈ H) (hr8 : spokes G H r ≠ 8)
    (hpq : p ≠ q) (hrq : r ≠ q) (hpr : p ≠ r)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hup : Bare G u p)
    (htH : t ∈ H) (ht8 : spokes G H t = 8) (htr : Bare G t r)
    (hlH : l ∉ H) (hul : Bare G u l) (hql : Bare G q l) (htl : Bare G t l) : False := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  let F := fun a => U.filter (Bare G a)
  let L := X.biUnion F
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hqX : q ∈ X := mem_sdiff.mpr ⟨ hqH,fun h => hq8 (mem_filter.mp h).2⟩
  have hrX : r ∈ X := mem_sdiff.mpr ⟨ hrH,fun h => hr8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨ huH,hu8⟩
  have htU : t ∈ U := mem_filter.mpr ⟨ htH,ht8⟩
  have huFp : u ∈ F p := mem_filter.mpr ⟨ huU,flipBare hup⟩
  have htFr : t ∈ F r := mem_filter.mpr ⟨ htU,flipBare htr⟩
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  have hq2 : (F q).card = 2 := hSix.2.2.1 q hqX
  obtain ⟨ z,hzF⟩ := card_pos.mp (by omega : 0 < (F q).card)
  have hzU := (mem_filter.mp hzF).1
  have hzq := flipBare (mem_filter.mp hzF).2
  obtain ⟨ J,hJ,hJ12,hJX,hJ6,hRet,hSel,hNoEx,hLow⟩ :=
    rank_twelve_no_p_ten_mixed_terminal_other_leaves_round4 ctx hH hAlpha hP h10
      (mem_filter.mp hzU).1 (mem_filter.mp hzU).2 hqH hq8 hzq
  have hqJ : q ∈ J := (mem_inter.mp (hJX.symm ▸ mem_singleton_self q)).1
  have huNotFq : u ∉ F q := fun h => Finset.disjoint_left.mp (hSix.2.2.2 p hpX q hqX hpq) huFp h
  have htNotFq : t ∉ F q := fun h => Finset.disjoint_left.mp (hSix.2.2.2 r hrX q hqX hrq) htFr h
  have huL : u ∈ L := mem_biUnion.mpr ⟨ p,hpX,huFp⟩
  have htL : t ∈ L := mem_biUnion.mpr ⟨ r,hrX,htFr⟩
  have huJ := (mem_inter.mp (hSel (mem_sdiff.mpr ⟨ huL,huNotFq⟩))).1
  have htJ := (mem_inter.mp (hSel (mem_sdiff.mpr ⟨ htL,htNotFq⟩))).1
  have hut : u ≠ t := by
    intro he; subst t
    exact Finset.disjoint_left.mp (hSix.2.2.2 p hpX r hrX hpr) huFp htFr
  have hqu : q ≠ u := by intro he; subst q; exact hq8 hu8
  have hqt : q ≠ t := by intro he; subst q; exact hq8 ht8
  have hlJ : l ∉ J := by intro hlJ; exact hJ hqJ hlJ hql.1.ne hql.1
  have hlz : l ≠ z := by intro he; subst l; exact hlH (mem_filter.mp hzU).1
  have hCap := hNoEx l hlJ hlz
  let B := J.filter (Bare G l)
  have hSub : ({q,u,t} : Finset (Fin 67)) ⊆ B := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with he | he | he
    · subst a; exact mem_filter.mpr ⟨ hqJ,flipBare hql⟩
    · subst a; exact mem_filter.mpr ⟨ huJ,flipBare hul⟩
    · subst a; exact mem_filter.mpr ⟨ htJ,flipBare htl⟩
  have hCard : ({q,u,t} : Finset (Fin 67)).card = 3 := by simp [hqu,hqt,hut]
  have hh := card_le_card hSub
  change B.card ≤ 2 at hCap
  omega
#print axioms rank_twelve_no_p_ten_mixed_low_no_cross_center_leaf_round4
end Erdos151.Order67
