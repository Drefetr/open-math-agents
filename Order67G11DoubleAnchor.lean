import Order67G11DoubleSaving
import Order67G11TenDebit
import Order67G11TwentyFiveGap

/-! Transfer the four units for each missed outsider to its heavy endpoint.
The clipped estimate at the pure vertex still uses the full 124 units. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67))

noncomputable def missed (v : Fin 67) := (univ.filter (Frontier.bad G v)).card

theorem only_pure (v : Fin 67) (h : missed G v ≠ 0) :
    G.degree v = 10 ∧ bareDegree G v = 10 := by
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have hit := (mem_filter.mp hz).2
  exact ⟨hit.2.1,hit.1.symm.trans hit.2.1⟩

variable (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
include h4 cap

theorem total_missed :
    (∑ v, missed G v) ≤ ∑ z, Frontier.debitLimit (bareDegree G z) := by
  have h := sum_le_sum (s := univ) (fun z _ => Frontier.bad_cap G h4 cap z)
  unfold missed
  simp_rw [card_filter] at h ⊢
  rw [sum_comm]
  exact h

theorem base (K : Nat) (v : Fin 67) :
    let d := G.degree v
    let b := bareDegree G v
    let t := highBareContacts G v
    let s := ∑ x ∈ coverOutsiders G v, contactLambda2 G v x
    (rates K).raw d b t ≤ s + 4 * missed G v ∧
    (rates K).raw d b t + ((rates K).clip d b t - (rates K).raw d b t) +
      TwentyFive.lowSlack G v ≤ s + clipSlack G v := by
  have old := strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl
  simp only [rates,TwentyFive.Budget.raw,TwentyFive.Budget.clip,Bool.false_eq_true,if_false,
    Nat.le_refl,true_or,if_true,TwentyFive.lowSlack]
  split
  · next g =>
    rw [cover_outsiders_eq_outsiderSet]
    have raw := Frontier.ten_debit h4 cap (g.1.trans g.2.symm) g.1
    have clip := Frontier.ten_clip h4 cap (g.1.trans g.2.symm) g.1
    refine ⟨raw,?_⟩
    rw [if_neg (by omega)]
    exact clip
  split <;> omega

#print axioms total_missed
#print axioms base
end Erdos151.Order67.G11.Double
