import Order67G11SmallLinks
import Order67G11CoreCharge
import Order67Generalisation12SharedRoot

/-! Physical lower bounds for the two clipped scores at safe caps through
thirteen. Keep the ordered high-pair correction separate from the raw
marked-incidence price, so a sharper count can reuse the same assembly. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)

noncomputable def sharpHighBudget (c : Nat) : Nat :=
  2 * (∑ y : Fin n, highBareContacts G y * (bareDegree G y - 1)) +
    c * (∑ v ∈ highSet G, (markedNbrs G v).card)

private theorem sharp_clip_cost :
    contactW2 G = ∑ v, clipCost (bareDegree G v) (highBareContacts G v) := by
  rw [contactW2_eq_scan,mul_sum]
  rfl

private theorem sharp_degree (v : Fin n) :
    G.degree v - bareDegree G v = (markedNbrs G v).card := by
  have := original_partition G v
  omega

private theorem sharp_all_cost (m : Fin n → Nat)
    (hm : ∀ v, m v ≤ (X v).link.edgeFinset.card) :
    contactAllBudget2 G (fun v => (X v).link) ≤
      ∑ v, allCost (G.degree v) (bareDegree G v) (m v) := by
  unfold contactAllBudget2
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  simp only [allCost,sharp_degree G,Nat.choose_two_right]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le_sub_left (hm v) _) _)

private theorem sharp_high_cost (c : Nat) :
    sharpHighBudget G c = ∑ v, (2*highBareContacts G v*(bareDegree G v-1) +
      if 6 ≤ bareDegree G v then c*(G.degree v-bareDegree G v) else 0) := by
  simp only [sharpHighBudget,sharp_degree G,sum_add_distrib,← sum_filter,
    mul_sum,mul_assoc]
  rfl

theorem clipped_lower_from_budgets (m : Fin n → Nat)
    (hm : ∀ v, m v ≤ (X v).link.edgeFinset.card)
    (c r : Nat)
    (hL : ∀ v, strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x)
    (ha : contactLambdaSum2 G univ + contactW2 G + 4*r ≤
      contactAllBudget2 G (fun v => (X v).link) + 4*contactPairBudget G)
    (hh : contactLambdaSum2 G (highSet G) + contactW2 G ≤
      sharpHighBudget G c + 4*contactPairBudget G + 2*r) :
    (-(4 * (contactPairBudget G : Int)) + 4*r ≤
      ∑ v, allContactAt n s (G.degree v) (bareDegree G v) (highBareContacts G v) (m v)) ∧
    (-(4 * (contactPairBudget G : Int)) - 2*r ≤
      ∑ v, highContactAt n s c (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  let L v := strongContactFloorAt n s (G.degree v) (bareDegree G v)
  have h1 := contact_floor_sum_le G univ L (fun v _ => hL v)
  have h2 := contact_floor_sum_le G (highSet G) L (fun v _ => hL v)
  dsimp only [L] at h1 h2
  rw [sharp_clip_cost] at ha hh
  rw [sharp_high_cost] at hh
  constructor
  · have cost := sharp_all_cost G X m hm
    simp only [allContactAt,Int.ofNat_eq_natCast,sum_sub_distrib,← Nat.cast_sum]
    omega
  · simp only [highContactAt,Int.ofNat_eq_natCast,sum_sub_distrib,← Nat.cast_sum]
    rw [← sum_filter]
    unfold highSet at h2 hh
    omega

theorem clipped_lower_at_of_floor
    (hd : ∀ v, G.degree v ≤ s)
    (hL : ∀ v, strongContactFloorAt n s (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, allContactAt n s (G.degree v) (bareDegree G v) (highBareContacts G v)
        (sharpLow (G.degree v-bareDegree G v) (X v).I.card (X v).low)) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, highContactAt n s (2*(s-2)) (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  have a := clipped_all_budget G (fun v => (X v).link)
    (fun v => (X v).tri.comap (X v).iso.toCopy.isContained) (fun v => (X v).extendsG)
  have b := clipped_high_budget G s hd
  have e : contactHighBudget2 G s = sharpHighBudget G (2*(s-2)) := by
    unfold contactHighBudget2 sharpHighBudget
    rw [← sum_mul,mul_add,mul_assoc,mul_comm _ (s-2)]
  rw [e] at b
  simpa using clipped_lower_from_budgets G X _ (fun v => sharp_low_le (X v))
    (2*(s-2)) 0 hL (by simpa using a) (by simpa using b)

theorem clipped_lower_at (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13) :
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, allContactAt n s (G.degree v) (bareDegree G v) (highBareContacts G v)
        (sharpLow (G.degree v-bareDegree G v) (X v).I.card (X v).low)) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      ∑ v, highContactAt n s (2*(s-2)) (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  exact clipped_lower_at_of_floor G X
    (fun v => by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v))
    (fun v => strongContactFloorAt_le_lambdaSum G v h4 cap hs)

#print axioms clipped_lower_at

end Erdos151.Order67.G11
