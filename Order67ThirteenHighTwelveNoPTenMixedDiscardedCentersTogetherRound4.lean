import Order67ThirteenHighTwelveNoPTenMixedLowNoCrossCenterLeafRound4
/-! A saturated discarded low sees one other center iff it sees both. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_discarded_centers_together_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r u l : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8)
    (hrH : r ∈ H) (hr8 : spokes G H r ≠ 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hup : Bare G u p)
    (hlH : l ∉ H) (hul : Bare G u l) :
    let U := H.filter (fun x => spokes G H x = 8)
    let F := fun a => U.filter (Bare G a)
    bareContacts G (insert q (F q) ∪ insert r (F r)) l = 2 →
      (Bare G q l ↔ Bare G r l) := by
  intro U F hTwo
  have hOne (q r : Fin 67) (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8)
      (hrH : r ∈ H) (hr8 : spokes G H r ≠ 8)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
      (hTwo : bareContacts G (insert q (F q) ∪ insert r (F r)) l = 2)
      (hql : Bare G q l) : Bare G r l := by
    let B := (insert q (F q) ∪ insert r (F r)).filter (Bare G l)
    have hSub : B ⊆ ({q,r} : Finset (Fin 67)) := by
      intro t ht
      have hlt := (mem_filter.mp ht).2
      rcases mem_union.mp (mem_filter.mp ht).1 with ht | ht
      · rcases mem_insert.mp ht with he | ht
        · subst t; simp
        · have hqt := (mem_filter.mp ht).2
          exact False.elim (hqt.2 ⟨ l,hql.1.symm,hlt.1⟩)
      · rcases mem_insert.mp ht with he | ht
        · subst t; simp
        · have htU := (mem_filter.mp ht).1
          have hrt := (mem_filter.mp ht).2
          exact False.elim (rank_twelve_no_p_ten_mixed_low_no_cross_center_leaf_round4
            ctx hH hAlpha hP h10 hpH hp8 hqH hq8 hrH hr8 hpq (Ne.symm hqr) hpr
              huH hu8 hup (mem_filter.mp htU).1 (mem_filter.mp htU).2 (flipBare hrt)
              hlH hul hql (flipBare hlt))
    have hCard : B.card = 2 := hTwo
    have hPair : ({q,r} : Finset (Fin 67)).card = 2 := by simp [hqr]
    have hEq : B = {q,r} := eq_of_subset_of_card_le hSub (by omega)
    have hrB : r ∈ B := hEq.symm ▸ (by simp : r ∈ ({q,r} : Finset (Fin 67)))
    exact flipBare (mem_filter.mp hrB).2
  constructor
  · exact hOne q r hqH hq8 hrH hr8 hpq hpr hqr hTwo
  · intro hrl
    have hTwo' : bareContacts G (insert r (F r) ∪ insert q (F q)) l = 2 := by simpa [union_comm] using hTwo
    exact hOne r q hrH hr8 hqH hq8 hpr hpq (Ne.symm hqr) hTwo' hrl
#print axioms rank_twelve_no_p_ten_mixed_discarded_centers_together_round4
end Erdos151.Order67
