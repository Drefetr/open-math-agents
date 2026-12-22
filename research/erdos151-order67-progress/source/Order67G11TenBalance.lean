import Order67G11TenScan
import Order67G11ForkCheap
import Order67G11EightAccounting

/-! For the moderate hit count the total of the signed corrections
is nonnegative. Higher hit counts use a separate graph bound. -/
namespace Erdos151.Order67.G11.Ten
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open Frontier.Transfer.Fork (hits richSet five)
open scoped Classical

def Within (G : SimpleGraph (Fin 67)) : Prop :=
  3*(hits G).card ≤ 5*(richSet G).card

theorem balanced (G : SimpleGraph (Fin 67)) (P : Schedule) (r : TwentyFive.Requirement)
    (s : Bool) (p : Nat) (permit : (plan P r s p).off)
    (enough : r.target = Nine.reqHit9.target → Within G) :
    Eight.Balanced G (plan P r s p) := by
  change p = 0 ∨ r.target = Nine.reqHit9.target at permit
  rcases permit with rfl|eq
  · simp [Eight.Balanced,plan,transfer]
  let A := live G univ
  let H := univ.filter fun v => flag A v = true ∧ G.degree v = 13 ∧
    bareDegree G v = 5 ∧ highBareContacts G v = 3
  have sub : H ⊆ hits G := by
    intro v hv
    obtain ⟨_,f,_,b,t⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨of_decide_eq_true f,b⟩,t⟩
  have big := enough eq
  unfold Within at big
  have h := card_le_card sub
  have lo : (0:Int) ≤ (richSet G).card * 5 - (H.card : Int)*3 := by omega
  unfold Eight.Balanced
  simp only [plan,transfer,← mul_sum,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) lo

#print axioms balanced
end Erdos151.Order67.G11.Ten
