import Order67G11LowPoint
import Order67G11LowExcess
import Order67G11OfferLink
import Order67G11CoreCharge

/-! The low-root contact constraint. Each low root receives at most
eight units from a low bare neighbour, eighteen plus excess from a high
bare neighbour, and twelve plus excess from a marked neighbour. Count
the two excesses at their source. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)

private theorem low_bare_limit (v : Fin n) :
    2*(∑ y ∈ univ.filter (Bare G v),(bareDegree G y-1)) ≤
      2*(4*(bareDegree G v - highBareContacts G v)+9*highBareContacts G v) +
      ∑ y ∈ univ.filter (Bare G v), 2*(bareDegree G y-10) := by
  let B := univ.filter (Bare G v)
  have sub := card_le_card (filter_subset_filter (Bare G v) (subset_univ (highSet G)))
  have row (y : Fin n) (_ : y ∈ B) :
      2*(bareDegree G y-1) ≤ (8 + (if 6 ≤ bareDegree G y then 10 else 0)) +
      2*(bareDegree G y-10) := by split <;> omega
  have h := sum_le_sum row
  have same : B.filter (fun y => 6 ≤ bareDegree G y) = (highSet G).filter (Bare G v) := by
    ext y
    simp [B,highSet,and_comm]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,same,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,← mul_sum] at h
  unfold highBareContacts bareDegree
  dsimp only [B,bareDegree] at h
  omega

private theorem low_mark_limit (v : Fin n) :
    (∑ y ∈ markedNbrs G v, markedPrice G X y v) ≤
      12*(G.degree v-bareDegree G v) +
      ∑ y ∈ markedNbrs G v, (markedPrice G X y v-12) := by
  have h := sum_le_sum (s := markedNbrs G v) (fun y _ =>
    show markedPrice G X y v ≤ 12 + (markedPrice G X y v-12) by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm] at h
  rw [original_partition,Nat.add_sub_cancel_left]
  exact h

private theorem low_bare_sum :
    (∑ v ∈ univ.filter (fun v => bareDegree G v < 6),
      ∑ y ∈ univ.filter (Bare G v), 2*(bareDegree G y-10)) =
      ∑ y, 2*(bareDegree G y-highBareContacts G y)*(bareDegree G y-10) := by
  have row (v : Fin n) :
      (∑ y ∈ univ.filter (Bare G v),2*(bareDegree G y-10)) =
      ∑ y, if Bare G y v then 2*(bareDegree G y-10) else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    rw [show Bare G v y ↔ Bare G y v from ⟨low_bare_flip G,low_bare_flip G⟩]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  let H := (highSet G).filter (Bare G y)
  let B := univ.filter (Bare G y)
  have sub : H ⊆ B := filter_subset_filter _ (subset_univ _)
  have cells : (univ.filter (fun v => bareDegree G v < 6)).filter (Bare G y) = B \ H := by
    ext v
    simp only [B,H,highSet,mem_sdiff,mem_filter,mem_univ,true_and]
    by_cases h : Bare G y v <;> simp [h,not_le]
  rw [← sum_filter,cells,sum_const,smul_eq_mul,card_sdiff_of_subset sub,mul_left_comm,← mul_assoc]
  rfl

private theorem low_mark_sum (m : Fin n → Nat) (hm : ∀ y, m y ≤ (X y).link.edgeFinset.card) :
    (∑ v ∈ univ.filter (fun v => bareDegree G v < 6),
      ∑ y ∈ markedNbrs G v, (markedPrice G X y v-12)) ≤
      ∑ y, lowExcess (G.degree y-bareDegree G y) (X y).I.card (m y) (bareDegree G y) := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)).trans ?_
  have as_filter (v : Fin n) :
      (∑ y ∈ markedNbrs G v, (markedPrice G X y v-12)) =
        ∑ y, if v ∈ markedNbrs G y then markedPrice G X y v - 12 else 0 := by
    rw [← sum_filter]
    congr 1
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,low_marked_flip G h⟩,
      fun h => low_marked_flip G (mem_filter.mp h).2⟩
  simp_rw [as_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  refine le_trans ?_ (low_link_excess (X y) (m y) (hm y))
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_subtype (markedNbrs G y) (fun _ => Iff.rfl)]
  apply sum_le_sum
  intro x _
  unfold markedPrice
  rw [dif_pos x.property]
  change 2*bareDegree G y + ((markedNbrs G y).card - 1 - (X y).link.degree x) - 12 ≤ _
  have h := (X y).link.degree_lt_card_verts x
  rw [Fintype.card_coe] at h
  omega

theorem low_contact_nonneg_of_floor (m : Fin n → Nat)
    (hm : ∀ y, m y ≤ (X y).link.edgeFinset.card)
    (hL : ∀ v, strongContactFloor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    0 ≤ ∑ v, lowContact (G.degree v) (bareDegree G v) (X v).I.card (m v)
      (highBareContacts G v) := by
  have row (v : Fin n) (_ : v ∈ univ.filter (fun y => bareDegree G y < 6)) :
      strongContactFloor (G.degree v) (bareDegree G v) -
        (2*(4*(bareDegree G v-highBareContacts G v)+9*highBareContacts G v) +
          12*(G.degree v-bareDegree G v)) ≤
      (∑ y ∈ univ.filter (Bare G v),2*(bareDegree G y-10)) +
        ∑ y ∈ markedNbrs G v, (markedPrice G X y v-12) := by
    have bound := (hL v).trans ((low_price_bound G X v).trans
      (Nat.add_le_add (low_bare_limit G v) (low_mark_limit G X v)))
    omega
  have total := sum_le_sum row
  rw [sum_add_distrib,low_bare_sum] at total
  have enough := total.trans (Nat.add_le_add_left (low_mark_sum G X m hm) _)
  simp only [lowContact,Int.ofNat_eq_natCast,sum_sub_distrib,← Nat.cast_sum]
  rw [← sum_filter,sum_add_distrib]
  omega

theorem low_contact_nonneg (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) :
    0 ≤ ∑ v, lowContact (G.degree v) (bareDegree G v) (X v).I.card
      (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) (highBareContacts G v) :=
  low_contact_nonneg_of_floor G X _ (fun v => full_low_le (X v))
    (fun v => strongContactFloor_le_lambdaSum G v h4 cap)

#print axioms low_contact_nonneg

end Erdos151.Order67.G11
