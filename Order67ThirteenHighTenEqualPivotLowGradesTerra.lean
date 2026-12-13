import Order67ThirteenHighTenEightNeighbourWeights

/-! Bare-low consequences at equality in the eight-high pivot budget. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (effective)
open scoped Classical

theorem eight_pivot_equal_budget_low_grades {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x : Fin 67} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z)
    (hx10 : bareDegree G x=10) (hx8 : bareContacts G H x=8)
    (hB : (∑ y ∈ H.filter (Bare G x), (bareDegree G y-5))=25)
    (hE : bareHighExcess G H (bareRow G x)=10) :
    let L := bareRow G x \ H
    L.card=2 ∧ 8 ≤ (∑ z ∈ L,bareDegree G z) ∧ ∀ z∈L, 3≤bareDegree G z ∧ bareDegree G z≤5 := by
  intro L
  let J := bareRow G x
  let P := H.filter (Bare G x)
  have hPc : P.card=8 := hx8
  have hJc : J.card=10 := (TwelveHighUpper.bare_row_card x).trans hx10
  have hPJ : J∩H=P := by ext z; simp [J,P,bareRow,and_comm]
  have hPart := card_sdiff_add_card_inter J H
  rw [hPJ,hPc,hJc] at hPart
  have hLc : L.card=2 := by change (J \ H).card=2; omega
  have hInd : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hLoc := ordinary_local_of_maximum_independent hInd (hJc.trans ha.symm)
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hInd hLoc hJc
  have hBalance := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ z ∈ J, bareDegree G z) = effective G J + ∑ z ∈ univ \ J, (bareContacts G J z-2) at hBalance
  have hEx := sum_le_sum_of_subset_of_nonneg
    (f := fun z => bareContacts G J z-2)
    (show H \ J ⊆ univ \ J from fun z hz => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩)
    (fun _ _ _ => Nat.zero_le _)
  have hExHigh := sum_le_sum (s := H \ J) (fun z _ =>
    Nat.sub_le_sub_right (show bareContacts G (J∩H) z ≤ bareContacts G J z from
      card_le_card (fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩)) 2)
  change bareHighExcess G H J ≤ ∑ z ∈ H \ J, (bareContacts G J z-2) at hExHigh
  change bareHighExcess G H J=10 at hE
  have hPG (z : Fin 67) (hz : z∈P) : bareDegree G z = 5+(bareDegree G z-5) := by
    have hh := hHigh z (mem_filter.mp hz).1
    omega
  change (∑ y∈P,(bareDegree G y-5))=25 at hB
  have hPsum : (∑ z ∈ P, bareDegree G z)=65 := by
    calc
      (∑ z ∈ P, bareDegree G z) = ∑ z ∈ P, (5+(bareDegree G z-5)) := sum_congr rfl hPG
      _ = (∑ z ∈ P, (5 : Nat)) + ∑ z ∈ P, (bareDegree G z-5) := sum_add_distrib
      _ = 65 := by rw [sum_const,smul_eq_mul,hPc,hB]
  have hSplit := sum_sdiff (f := bareDegree G) (show J∩H ⊆ J from inter_subset_left)
  have hSet : J \ (J∩H)=J \ H := by ext z; simp
  rw [hSet,hPJ] at hSplit
  have hLsum : 8 ≤ ∑ z∈L,bareDegree G z := by
    change 8 ≤ ∑ z∈J \ H,bareDegree G z
    change 63 ≤ effective G J at hFloor
    omega
  refine ⟨hLc,hLsum,?_⟩
  intro z hz
  have hLow : bareDegree G z≤5 := ctx.lowGrade z (mem_sdiff.mp hz).2
  have hOther := sum_le_sum (s:=L.erase z) (g:=fun _ => 5)
    (fun v hv => ctx.lowGrade v (mem_sdiff.mp (mem_erase.mp hv).2).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,hLc] at hOther
  have hTotal := sum_erase_add L (bareDegree G) hz
  exact ⟨by omega,hLow⟩

#print axioms eight_pivot_equal_budget_low_grades
end Erdos151.Order67.RankTenJoint
