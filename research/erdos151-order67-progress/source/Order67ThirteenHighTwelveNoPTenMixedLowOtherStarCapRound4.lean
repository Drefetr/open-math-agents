import Order67ThirteenHighTwelveNoPTenMixedLowThreeLeavesRound4
/-! A spoke of one star meets at most one vertex of either other star. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_low_other_star_cap_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8)
    (hpq : p ≠ q) (huH : u ∈ H) (hu8 : spokes G H u = 8) (hup : Bare G u p)
    (hlH : l ∉ H) (hul : Bare G u l) :
    let U := H.filter (fun x => spokes G H x = 8)
    let F := fun r => U.filter (Bare G r)
    bareContacts G (insert q (F q)) l ≤ 1 := by
  intro U F
  let X := H \ U
  let L := X.biUnion F
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hqX : q ∈ X := mem_sdiff.mpr ⟨ hqH,fun h => hq8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨ huH,hu8⟩
  have huFp : u ∈ F p := mem_filter.mpr ⟨ huU,flipBare hup⟩
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  have hDis : Disjoint (F p) (F q) := hSix.2.2.2 p hpX q hqX hpq
  have huNotFq : u ∉ F q := fun h => Finset.disjoint_left.mp hDis huFp h
  have hLow := rank_twelve_no_p_ten_mixed_low_three_leaves_round4 ctx hH hAlpha hP h10 l hlH
  change bareContacts G L l ≤ 3 ∧ (bareContacts G L l = 3 → ∀ r ∈ X, bareContacts G (F r) l = 1) at hLow
  have hFqCap : bareContacts G (F q) l ≤ 1 := by
    by_contra hn
    have hFq2 : 2 ≤ bareContacts G (F q) l := by omega
    let B := (F q).filter (Bare G l)
    have huB : u ∉ B := fun h => huNotFq (mem_filter.mp h).1
    have hSub : insert u B ⊆ L.filter (Bare G l) := by
      intro t ht
      rcases mem_insert.mp ht with he | ht
      · subst t
        have huL : u ∈ L := mem_biUnion.mpr ⟨ p,hpX,huFp⟩
        exact mem_filter.mpr ⟨ huL,flipBare hul⟩
      · have htFq := (mem_filter.mp ht).1
        have htL : t ∈ L := mem_biUnion.mpr ⟨ q,hqX,htFq⟩
        exact mem_filter.mpr ⟨ htL,(mem_filter.mp ht).2⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem huB] at hh
    change bareContacts G (F q) l + 1 ≤ bareContacts G L l at hh
    have hEq : bareContacts G L l = 3 := by omega
    have hOne := hLow.2 hEq q hqX
    omega
  by_cases hlq : Bare G l q
  · have hSub : (insert q (F q)).filter (Bare G l) ⊆ {q} := by
      intro t ht
      have hlt := (mem_filter.mp ht).2
      rcases mem_insert.mp (mem_filter.mp ht).1 with he | he
      · subst t; simp
      · have hqt := (mem_filter.mp he).2
        exact False.elim (hqt.2 ⟨ l,hlq.1,hlt.1⟩)
    have hh := card_le_card hSub
    simp only [card_singleton] at hh
    exact hh
  · have heq : (insert q (F q)).filter (Bare G l) = (F q).filter (Bare G l) := by
      ext t
      by_cases ht : t = q
      · subst t; simp [hlq]
      · simp [ht]
    change ((insert q (F q)).filter (Bare G l)).card ≤ 1
    rw [heq]
    exact hFqCap
#print axioms rank_twelve_no_p_ten_mixed_low_other_star_cap_round4
end Erdos151.Order67
