import Order67ThirteenHighTenEightNeighbourWeights

/-! Every grade-ten bare row has a large high-grade sum. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (effective)
open scoped Classical

theorem grade_ten_bare_high_grade_sum {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {x : Fin 67} (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hx10 : bareDegree G x=10) :
    5*bareContacts G H x+21 ≤ ∑ y ∈ H.filter (Bare G x), bareDegree G y := by
  let J := bareRow G x
  let P := H.filter (Bare G x)
  have hJ : J.card=10 := (TwelveHighUpper.bare_row_card x).trans hx10
  have hJP : J∩H=P := by ext z; simp [J,P,bareRow,and_comm]
  have hInd : G.IsIndepSet J := TwelveHighUpper.bare_row_independent x
  have hLocal := ordinary_local_of_maximum_independent hInd (hJ.trans ha.symm)
  have hFloor := effective_floor_at_local_ten ctx.fourFree ctx.no14 hInd hLocal hJ
  change 63 ≤ effective G J at hFloor
  have hxJ : x∉J := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContact : bareContacts G J x=10 := by
    change (J.filter (Bare G x)).card=10
    rw [(filter_eq_self (s := J)).mpr (fun z hz => (mem_filter.mp hz).2),hJ]
  have hEx := single_le_sum (s:=univ \ J) (f:=fun z => bareContacts G J z-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)
  have hBalance := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ z∈J,bareDegree G z)=effective G J+∑ z∈univ \ J,(bareContacts G J z-2) at hBalance
  have hRaw := ctx.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  rw [hJP] at hRaw hPart
  have hPc : P.card=bareContacts G H x := rfl
  change 5*bareContacts G H x+21 ≤ ∑ y∈P,bareDegree G y
  omega

theorem grade_ten_five_high_at_most_two_low_grades {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum=10)
    (hx10 : bareDegree G x=10) (hx5 : bareContacts G H x=5) :
    ((H.filter (Bare G x)).filter fun y => bareDegree G y≤8).card ≤ 2 := by
  let P := H.filter (Bare G x)
  let k := (P.filter fun y => bareDegree G y≤8).card
  have hP : P.card=5 := hx5
  have hFloor := grade_ten_bare_high_grade_sum ctx ha hx10
  change 5*bareContacts G H x+21 ≤ ∑ y∈P,bareDegree G y at hFloor
  have hEach (y : Fin 67) (_ : y∈P) :
      bareDegree G y+(if bareDegree G y≤8 then 2 else 0) ≤ 10 := by
    have hMax := (bare_degree_le_independence_number G y).trans_eq ha
    split <;> omega
  have hSum := sum_le_sum hEach
  have hK : (∑ y∈P,if bareDegree G y≤8 then 2 else 0)=2*k := by
    rw [←sum_filter,sum_const,smul_eq_mul]; omega
  simp only [sum_add_distrib,hK,sum_const,smul_eq_mul,hP] at hSum
  change k≤2
  omega

#print axioms grade_ten_bare_high_grade_sum
#print axioms grade_ten_five_high_at_most_two_low_grades
end Erdos151.Order67.RankTenJoint
