import Order67ThirteenHighTenJointBounds

/-! One candidate grade must support both terms of each weighted anchor bound. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows effective)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem sum_weighted_anchor_bound (w cap : ℕ) (contacts score : Fin 67 → ℕ)
    (hCap : ∀ x ∈ I ∩ H, contacts x ≤ cap)
    (hScore : ∀ x ∈ I ∩ H,
      w * (bareDegree G x - 5) + contacts x ≤ score x + purity G x) :
    w * gradeBonus G H I + cap * (I ∩ H).card ≤
      (∑ x ∈ I ∩ H, score x) + (∑ x ∈ I ∩ H, (cap - contacts x + purity G x)) := by
  have hEach (x : Fin 67) (hx : x ∈ I ∩ H) :
      w * (bareDegree G x - 5) + cap ≤ score x + (cap - contacts x + purity G x) := by
    have h1 := hCap x hx
    have h2 := hScore x hx
    omega
  have h := sum_le_sum hEach
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.mul_comm (I ∩ H).card cap,sum_add_distrib] at h
  exact h

theorem rooted_weighted_scores (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    {x : Fin 67} (hx : x ∈ H \ I) {f rb ro q : ℕ}
    (hf : 5 * I.card + f ≤ effective G I) (hb : rb ≤ bareContacts G I x) (ho : ro ≤ ordinaryContacts G I x)
    (hq : q ≤ ordinaryContacts G (I \ H) x)
    (w : ℕ) (degreeScore lowScore : Fin 67 → ℕ)
    (hDegreeScore : ∀ y ∈ I ∩ H,
      w * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y)
    (hLowScore : ∀ y ∈ I ∩ H,
      w * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤ lowScore y + purity G y) :
    let E := bareHighExcess G H I
    let T := max 2 (bareContacts G (I ∩ H) x)
    let required := f + E + (rb - T)
    w * required + 13 * (I ∩ H).card + 134 + E + (ro - T) ≤ (∑ y ∈ I ∩ H, degreeScore y) + 17 * I.card ∧
    w * required + 15 * (I ∩ H).card + 108 + q ≤ (∑ y ∈ I ∩ H, lowScore y) + 17 * I.card := by
  intro E T required
  have hD : ∀ y, G.degree y ≤ 13 := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe))
  have hL (y : Fin 67) : ordinaryContacts G (lows H) y ≤ 15 := by
    have h := degree_partition G H y
    have hCap := hD y
    omega
  have hAD := sum_weighted_anchor_bound (G := G) (H := H) (I := I) w 13 (fun y => G.degree y) degreeScore
    (fun y _ => hD y) hDegreeScore
  have hAL := sum_weighted_anchor_bound (G := G) (H := H) (I := I) w 15 (ordinaryContacts G (lows H)) lowScore
    (fun y _ => hL y) hLowScore
  change _ ≤ (∑ y ∈ I ∩ H, degreeScore y) + ordinaryCost G H I at hAD
  change _ ≤ (∑ y ∈ I ∩ H, lowScore y) + lowCost G H I at hAL
  have hA : required ≤ gradeBonus G H I := raw_joint_root ctx hHigh hI hx hf hb
  have hi := Nat.mul_le_mul_left w hA
  have hCostD := ordinary_joint_root ctx.fourFree hI hLocal (fun y _ => hD y) hx ho
  change 134 + ordinaryCost G H I + E + (ro - T) ≤ 17 * I.card at hCostD
  have hCostL := low_cost_bound_root ctx.fourFree hI hLocal (fun y _ => hD y) hx hq
  rw [hH] at hCostL
  exact ⟨by omega,by omega⟩

#print axioms sum_weighted_anchor_bound
#print axioms rooted_weighted_scores
end Erdos151.Order67.RankTenJoint
