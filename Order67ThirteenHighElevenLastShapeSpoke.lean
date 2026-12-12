import Order67ThirteenHighElevenLastShapeCentre
import Order67ThirteenHighElevenActualLowIncidence

/-! A grade-nine spoke forces another grade nine away from the grade-ten centre. -/
namespace Erdos151.Order67.RankElevenLastShape
open Finset SimpleGraph
open ManyHigh (bareRow)
open RankElevenLowIncidence (actual_grade_nine_probe)
open scoped Classical

theorem spoke_forces_nine_nonneighbour {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 11) {p z : Fin 67}
    (hzH : z ∈ H) (hz9 : bareDegree G z = 9) (hp10 : bareDegree G p = 10)
    (hp : p ∈ bareRow G z ∩ H) (hThree : (bareRow G z ∩ H).card = 3)
    (hCap : ∀ y ∈ H, y ≠ p → bareDegree G y ≤ 9) :
    ∃ y ∈ H, y ≠ p ∧ ¬G.Adj p y ∧ bareDegree G y = 9 := by
  by_contra hNo
  have hSmall (y : Fin 67) (hy : y ∈ H) (hyp : y ≠ p) (hn : ¬G.Adj p y) : bareDegree G y ≤ 8 := by
    have h9 := hCap y hy hyp
    by_contra! hBig
    exact hNo ⟨y,hy,hyp,hn,by omega⟩
  obtain ⟨e,hn,hfloor,hout,_⟩ := actual_grade_nine_probe ctx ha hz9
  let A := bareRow G z ∩ H
  let S := e.J ∩ H
  have hA : A.card = 3 := hThree
  have hSz := e.bare_row_bounds.1
  have hCt := e.bare_row_bounds.2.2.2
  rw [hz9] at hSz hCt
  have hGrow := e.high_growth
  change S.card + (A \ e.J).card ≤ A.card + 2*e.steps at hGrow
  have hFloor := e.raw_root_floor ctx hzH hout
  have hf : 11*e.J.card + 16 ≤ e.raw+47+e.J.card := by omega
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ y ∈ S, bareDegree G y at hRaw
  have hSplit := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hSplit
  have ha11 := e.independent.card_le_indepNum.trans_eq ha
  by_cases hpJ : p ∈ e.J
  · have hpS : p ∈ S := mem_inter.mpr ⟨hpJ,(mem_inter.mp hp).2⟩
    have hB := sum_le_sum (s := S.erase p) (fun y hy =>
      hSmall y (mem_inter.mp (mem_erase.mp hy).2).2 (mem_erase.mp hy).1
        (fun h => e.independent hpJ (mem_inter.mp (mem_erase.mp hy).2).1 h.ne h))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hpS] at hB
    have hSum := sum_erase_add S (bareDegree G) hpS
    have hPos := card_pos.mpr ⟨p,hpS⟩
    exact spoke_without_nine_x_centre_present (n := e.J.card) (t := S.card) (B := e.raw)
      (by omega) ha11 (by omega) (by omega) hf
  · have hPos : 0 < (A \ e.J).card := card_pos.mpr ⟨p,mem_sdiff.mpr ⟨hp,hpJ⟩⟩
    have hLost := (card_le_card (sdiff_subset_sdiff_left e.J (inter_subset_left : A ⊆ bareRow G z))).trans
      (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
    have hKeep := e.retains_contacts A inter_subset_left
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A ∩ e.J).card by omega)
    obtain ⟨hyA,hyJ⟩ := mem_inter.mp hy
    have hyp : y ≠ p := fun he => hpJ (he ▸ hyJ)
    have hpInd := TwelveHighUpper.bare_row_independent (G := G) z
    have hy8 := hSmall y (mem_inter.mp hyA).2 hyp
      (fun he => hpInd (mem_inter.mp hp).1 (mem_inter.mp hyA).1 he.ne he)
    have hyS : y ∈ S := mem_inter.mpr ⟨hyJ,(mem_inter.mp hyA).2⟩
    have hB := sum_le_sum (s := S.erase y) (fun v hv =>
      hCap v (mem_inter.mp (mem_erase.mp hv).2).2 (fun he => hpJ (he ▸ (mem_inter.mp (mem_erase.mp hv).2).1)))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hyS] at hB
    have hSum := sum_erase_add S (bareDegree G) hyS
    have hSP := card_pos.mpr ⟨y,hyS⟩
    exact spoke_without_nine_x_centre_absent (n := e.J.card) (t := S.card) (B := e.raw)
      (by omega) ha11 (by omega) (by omega) hf

#print axioms spoke_forces_nine_nonneighbour
end Erdos151.Order67.RankElevenLastShape
