import Order67ThirteenHighTenExteriorHistogramOriginal
import Order67ThirteenHighTenExteriorHistogramTerminal
import Order67ThirteenHighTenExteriorPivotFullLedgerTerra

namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph EightExterior
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical

theorem rank_ten_original_eight_exterior_budget {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    (∑ y∈P,(bareDegree G y-5))≤25 ∧ bareHighExcess G H (bareRow G x)≤10 := by
  intro H x hx10 hx8 P
  apply eight_pivot_grades_of_exterior_terminals hG hc hn ha x hx10 hx8
  intro y hy casesY
  let d := bareContacts G H
  let J := bareRow G x
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hxH : x ∈ H := by by_contra hh; have := hLow x hh; omega
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  have hPc : P.card=8 := hx8
  have hPJ : J ∩ H = P := by ext z; simp [J,P,bareRow,and_comm]
  have hi : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hO : (H \ J).card=5 := by
    have hh := card_sdiff_add_card_inter H J
    rw [inter_comm,hPJ,hPc,hH] at hh
    omega
  have hCross (y : Fin 67) (hy : y ∈ P) : bareContacts G (H \ J) y = bareContacts G H y := by
    have hyJH : y ∈ J ∩ H := by rw [hPJ]; exact hy
    have hyJ := (mem_inter.mp hyJH).1
    have hZ : bareContacts G (H ∩ J) y=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun z hz => hi hyJ (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
    simpa only [hZ,add_zero] using bareContacts_partition (G := G) (I := H) (H := J) y
  have hd (y : Fin 67) (hy : y∈P) : 1≤d y ∧ d y≤5 := by
    have hb := (mem_filter.mp hy).2
    refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare hb⟩⟩,?_⟩
    change bareContacts G H y ≤ 5
    rw [←hCross y hy,←hO]
    exact card_le_card (filter_subset _ _)
  have small : d y≤2 := by
    rcases casesY with h|h|h <;> exact h.1.le.trans (by decide)
  obtain ⟨I,e,w,_,_,_,_,_,rest⟩ := eight_exterior_pivot_full_ledger ctx hH ha hxH hx10 hx8 hy
    (by rcases casesY with h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h)
  obtain ⟨mj,ht,second,first,strong,other⟩ := rest
  have cw : bareContacts G P w≤8 := by
    rw [←hPc]
    exact card_le_card (filter_subset _ _)
  exact has_terminal_of_physical_ledger P d hy small hPc hd cw ht mj first second strong other

#print axioms rank_ten_original_eight_exterior_budget
end Erdos151.Order67.RankTenJoint
