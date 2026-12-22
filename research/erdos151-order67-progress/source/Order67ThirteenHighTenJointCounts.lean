import Order67ThirteenHighTenSpokesSevenClose
import Order67ManyHighUpperGrades
import Order67NormalForm

/-! Grade bonuses and ordinary costs on actual high anchors at order 67. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective lows spokes)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

noncomputable def purity (G : SimpleGraph (Fin 67)) (x : Fin 67) : ℕ := if PureAt G x then 1 else 0
noncomputable def gradeBonus (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ x ∈ I ∩ H, (bareDegree G x - 5)
noncomputable def spokeDeficit (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ x ∈ I ∩ H, (7 - spokes G H x)
noncomputable def ordinaryCost (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ x ∈ I ∩ H, (13 - G.degree x + purity G x)
noncomputable def lowCost (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ x ∈ I ∩ H, (15 - ordinaryContacts G (lows H) x + purity G x)
noncomputable def bareHighExcess (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ y ∈ H \ I, (bareContacts G (I ∩ H) y - 2)
noncomputable def ordinaryExcess (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) : ℕ :=
  ∑ y ∈ univ \ I, (ordinaryContacts G I y - 2)

theorem seven_spokes (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10) :
    ∀ x ∈ H, spokes G H x ≤ 7 := fun _ hx =>
  ElevenHighThirteen.ten_spokes_le_seven_of_thirteen_highs ctx.fourFree ctx.no14 hAlpha ctx.lowGrade hH hx

theorem grade_bonus_raw (ctx : ManyHigh.Context G H) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + gradeBonus G H I := by
  have hRaw := ctx.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hExact : (∑ x ∈ I ∩ H, bareDegree G x) = 5 * (I ∩ H).card + gradeBonus G H I := by
    have h (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x = 5 + (bareDegree G x - 5) := by
      have hPos := hHigh x (mem_inter.mp hx).2
      omega
    rw [sum_congr rfl h,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm (I ∩ H).card 5]
    rfl
  omega

private theorem deficit_eight_eq (hSp : ∀ x ∈ H, spokes G H x ≤ 7) :
    ManyHigh.spokeDeficit G H I = spokeDeficit G H I + (I ∩ H).card := by
  have h (x : Fin 67) (hx : x ∈ I ∩ H) : 8 - spokes G H x = (7 - spokes G H x) + 1 := by
    have h7 := hSp x (mem_inter.mp hx).2
    omega
  unfold ManyHigh.spokeDeficit
  rw [sum_congr rfl h,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rfl

theorem bare_low_budget (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hI : G.IsIndepSet I) {f : ℕ} (hf : 5 * I.card + f ≤ effective G I) :
    f + spokeDeficit G H I ≤ 26 := by
  have h := ctx.unmarked_budget hI
  rw [deficit_eight_eq (seven_spokes ctx hH hAlpha),hH] at h
  omega

theorem bare_low_budget_root (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hI : G.IsIndepSet I) {x : Fin 67} (hx : x ∈ H \ I)
    {f q : ℕ} (hf : 5 * I.card + f ≤ effective G I) (hq : q ≤ bareContacts G (I \ H) x) :
    f + spokeDeficit G H I + q ≤ 26 := by
  have h := ctx.marked_budget hI hx
  rw [deficit_eight_eq (seven_spokes ctx hH hAlpha),hH] at h
  omega

theorem ordinary_local_degree_sum (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) :
    134 + ordinaryExcess G I + (∑ x ∈ I, purity G x) ≤ 4 * I.card + (∑ x ∈ I, G.degree x) := by
  let P := I.filter (PureAt G)
  have hPriv := ordinary_private_budget_of_local hG hLocal (P := P) (filter_subset _ _)
    (fun x hx => (mem_filter.mp hx).2)
  have hSum := ordinary_private_card_add_degree_sum hI hLocal.1
  change (∑ x ∈ I, G.degree x) + _ = 2 * (67 - I.card) + ordinaryExcess G I at hSum
  have hP : P.card = ∑ x ∈ I, purity G x := by
    unfold purity
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hP] at hPriv
  have hSize : I.card ≤ 67 := by simpa using card_le_univ I
  omega

theorem ordinary_cost_bound (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hDegree : ∀ x ∈ I, G.degree x ≤ 13) :
    134 + ordinaryCost G H I + ordinaryExcess G I ≤ 17 * I.card := by
  have hSum := ordinary_local_degree_sum hG hI hLocal
  have hFull : (∑ x ∈ I, G.degree x) + (∑ x ∈ I, (13 - G.degree x + purity G x)) =
      13 * I.card + (∑ x ∈ I, purity G x) := by
    have hEach (x : Fin 67) (hx : x ∈ I) :
        G.degree x + (13 - G.degree x + purity G x) = 13 + purity G x := by
      have hd := hDegree x hx
      omega
    rw [← sum_add_distrib,sum_congr rfl hEach,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm I.card 13]
  have hD := sum_le_sum_of_subset_of_nonneg (s := I ∩ H) (t := I) (f := fun x => 13 - G.degree x + purity G x)
    inter_subset_left (fun _ _ _ => Nat.zero_le _)
  change ordinaryCost G H I ≤ _ at hD
  omega

#print axioms seven_spokes
#print axioms grade_bonus_raw
#print axioms bare_low_budget_root
#print axioms ordinary_local_degree_sum
#print axioms ordinary_cost_bound
end Erdos151.Order67.RankTenJoint
