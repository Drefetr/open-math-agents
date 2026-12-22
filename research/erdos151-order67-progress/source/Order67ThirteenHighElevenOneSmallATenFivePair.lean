import Order67ThirteenHighElevenOneSmallATerminal
import Order67ThirteenHighElevenOneSmallNoElevenPair

/-! A (9,7) spoke on a small star forces two (10,5) residual highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_small_star_a_forces_ten_five_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p ≤ 3) (huS : u ∈ H.filter (Bare G p))
    (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) :
    let W := (H \ insert p (isolates G H)) \ H.filter (Bare G p)
    spokes G H p = 3 ∧
      ∃ q ∈ W, ∃ w ∈ W, q ≠ w ∧ ¬ G.Adj q w ∧
        bareDegree G q = 10 ∧ spokes G H q = 5 ∧
        bareDegree G w = 10 ∧ spokes G H w = 5 := by
  intro W
  obtain ⟨J,hJ,_,hJ2,hNoP,hSum,hδ⟩ := rank_eleven_one_eight_small_star_a_terminal
    c hH hAlpha hOne hp hp11 hp3 huS hu9 hu7
  change 20 ≤ (∑ x ∈ J ∩ W, bareDegree G x) at hSum
  change (∑ x ∈ J ∩ W, (7 - spokes G H x)) ≤ 1 + spokes G H p at hδ
  obtain ⟨q,w,hqw,hEq⟩ := card_eq_two.mp (show (J ∩ W).card = 2 from hJ2)
  have hq : q ∈ J ∩ W := hEq.symm ▸ (by simp : q ∈ ({q,w} : Finset (Fin 67)))
  have hw : w ∈ J ∩ W := hEq.symm ▸ (by simp : w ∈ ({q,w} : Finset (Fin 67)))
  have hMiss := hJ (mem_inter.mp hq).1 (mem_inter.mp hw).1 hqw
  have hGrade (x : Fin 67) (hx : x ∈ J ∩ W) : bareDegree G x ≤ 10 := by
    have hxH := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).2).1).1
    have hCap := (bare_degree_le_independence_number G x).trans_eq hAlpha
    by_contra! h
    have hx11 : bareDegree G x = 11 := by omega
    have hxδ := single_le_sum (s := J ∩ W) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) hx
    have hx3 : 3 ≤ spokes G H x := by omega
    rcases mem_insert.mp (hEq ▸ hx) with he | he
    · subst x
      exact rank_eleven_one_eight_small_star_no_eleven_residual_pair c hH hAlpha hOne hp hp11 hp3
        (mem_inter.mp hq).2 (mem_inter.mp hw).2 hqw hMiss hx11 hx3
    · have hew := mem_singleton.mp he
      subst x
      exact rank_eleven_one_eight_small_star_no_eleven_residual_pair c hH hAlpha hOne hp hp11 hp3
        (mem_inter.mp hw).2 (mem_inter.mp hq).2 (Ne.symm hqw) (fun h => hMiss h.symm) hx11 hx3
  rw [hEq,sum_insert (by simpa using hqw),sum_singleton] at hSum
  have hq10 : bareDegree G q = 10 := by
    have hqG := hGrade q hq
    have hwG := hGrade w hw

    omega
  have hw10 : bareDegree G w = 10 := by
    have hqG := hGrade q hq
    have hwG := hGrade w hw
    omega
  have hqH := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hq).2).1).1
  have hwH := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hw).2).1).1
  have hqS := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hqH hq10
  have hwS := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hwH hw10
  have hq5le : spokes G H q ≤ 5 := by
    by_contra! h
    exact hNoP q hq ⟨hq10,by omega⟩
  have hw5le : spokes G H w ≤ 5 := by
    by_contra! h
    exact hNoP w hw ⟨hw10,by omega⟩
  rw [hEq,sum_insert (by simpa using hqw),sum_singleton] at hδ
  exact ⟨by omega,q,(mem_inter.mp hq).2,w,(mem_inter.mp hw).2,hqw,hMiss,
    hq10,by omega,hw10,by omega⟩

#print axioms rank_eleven_one_eight_small_star_a_forces_ten_five_pair
end Erdos151.Order67
