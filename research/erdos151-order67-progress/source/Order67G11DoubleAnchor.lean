import Order67G11DoubleSaving
import Order67G11TenDebit
import Order67G11TwentyFiveGap

/-! Transfer the four units for each missed outsider to its heavy endpoint.
The clipped estimate at the pure vertex still uses the full 124 units. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67))

noncomputable def missed (v : Fin 67) : Nat :=
  ∑ z, if Frontier.bad G v z then 2 * (bareDegree G z - 10) else 0

theorem only_pure (v : Fin 67) (h : missed G v ≠ 0) :
    G.degree v = 10 ∧ bareDegree G v = 10 := by
  by_contra bad
  apply h
  unfold missed
  apply sum_eq_zero
  intro z _
  split
  · next hb =>
    exact (bad ⟨hb.2.1,hb.1.symm.trans hb.2.1⟩).elim
  · rfl

variable (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
include h4 cap

theorem total_missed :
    (∑ v, missed G v) ≤ ∑ z, Frontier.endpointCharge (bareDegree G z) := by
  unfold missed
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  let w := 2 * (bareDegree G z - 10)
  have hsum : (∑ v, (if Frontier.bad G v z then w else 0)) =
      w * (univ.filter (fun v => Frontier.bad G v z)).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  have hcard := Frontier.bad_cap G h4 cap z
  calc
    (∑ v, (if Frontier.bad G v z then w else 0)) =
        w * (univ.filter (fun v => Frontier.bad G v z)).card := hsum
    _ ≤ w * Frontier.debitLimit (bareDegree G z) := Nat.mul_le_mul_left _ hcard
    _ = Frontier.endpointCharge (bareDegree G z) := by
        unfold w Frontier.endpointCharge Frontier.debitLimit
        by_cases h11 : bareDegree G z = 11
        · simp [h11]
        by_cases h12 : bareDegree G z = 12
        · simp [h11,h12]
        simp [h11,h12]

theorem base (K : Nat) (v : Fin 67) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let s := ∑ x ∈ coverOutsiders G v, contactLambda2 G v x
    (rates K).raw d b t ≤ s + missed G v ∧
    (rates K).raw d b t + ((rates K).clip d b t - (rates K).raw d b t) +
      TwentyFive.lowSlack G v ≤ s + clipSlack G v := by
  have old := strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl
  simp only [rates,TwentyFive.Budget.raw,TwentyFive.Budget.clip,Bool.false_eq_true,if_false,
    Nat.le_refl,true_or,if_true,TwentyFive.lowSlack]
  split
  · next g =>
    rw [cover_outsiders_eq_outsiderSet]
    have pure10 : G.degree v = bareDegree G v := g.1.trans g.2.symm
    have raw := Frontier.Debit.ten_missed_weighted h4 cap pure10 g.1
    have hbad (z : Fin 67) : Frontier.bad G v z ↔ Frontier.missedHeavy G v z := by
      constructor
      · intro h
        exact h.2.2
      · intro h
        exact ⟨pure10,g.1,h⟩
    have heq : missed G v = Frontier.Debit.weightedExternal G v := by
      unfold missed Frontier.Debit.weightedExternal Frontier.Debit.weight
      apply sum_congr rfl
      intro z _
      simp [hbad z]
    have hcounts := Frontier.Debit.weightedExternal_eq_counts (G:=G) (x:=v) h4 cap
    have hraw : 124 ≤ (∑ x ∈ outsiderSet G v, contactLambda2 G v x) + missed G v := by
      rw [heq,hcounts]
      omega
    have clip := Frontier.ten_clip h4 cap pure10 g.1
    refine ⟨hraw,?_⟩
    rw [if_neg (by omega)]
    exact clip
  split <;> omega

#print axioms total_missed
#print axioms base
end Erdos151.Order67.G11.Double
