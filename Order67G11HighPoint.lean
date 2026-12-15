import Order67G11SharpPairs

/-! Upper bounds on a single root's contacts before and after clipping
all outsiders of high bare degree. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (hd : ∀ y, G.degree y ≤ s)
  (hs : 7 ≤ s) (hK : Erdos151.Order67.highCount G ≤ K) (v : Fin n) (hv : 6 ≤ bareDegree G v)

noncomputable def markedHighContacts : Nat :=
  ((markedNbrs G v).filter fun y => y ∈ highSet G).card

theorem markedHighContacts_le : markedHighContacts G v ≤ G.degree v - bareDegree G v := by
  rw [original_partition G v,Nat.add_sub_cancel_left]
  exact card_le_card (filter_subset _ _)

include hK hv in
theorem high_contact_partition :
    ((outsiderSet G v) ∩ highSet G).card +
      highBareContacts G v + markedHighContacts G v + 1 ≤ K := by
  have a : ((outsiderSet G v) ∩ highSet G) =
      (highSet G).filter fun y => y ≠ v ∧ ¬ G.Adj v y := by
    ext y
    simp [outsiderSet,and_comm]
  have b : ((markedNbrs G v).filter fun y => y ∈ highSet G) =
      (highSet G).filter fun y => G.Adj v y ∧ ¬ Bare G v y := by
    ext y
    simp [markedNbrs,and_comm]
  have c : ((highSet G).filter fun y => y = v).card = 1 := by
    rw [filter_eq',if_pos (show v ∈ highSet G from mem_filter.mpr ⟨mem_univ _,hv⟩),card_singleton]
  apply le_trans _ (show (highSet G).card ≤ K from hK)
  unfold markedHighContacts highBareContacts
  rw [a,b,← c]
  simp only [card_filter,← sum_add_distrib]
  rw [show (highSet G).card = ∑ _y ∈ highSet G, 1 by simp]
  apply sum_le_sum
  intro y _
  by_cases h : Bare G v y
  · simp [h,h.1,h.1.ne.symm]
  by_cases ad : G.Adj v y
  · simp [h,ad,ad.ne.symm]
  by_cases eq : y = v
  · subst y; simp [h]
  · simp [h,ad,eq]

include hK hv in
theorem high_contacts_le : highBareContacts G v + markedHighContacts G v + 1 ≤ K := by
  have := high_contact_partition G hK v hv
  omega

include hd hs in
private theorem marked_cost (y : Fin n) (hy : y ∈ markedNbrs G v) :
    ((outsiderSet G v).filter (G.Adj y)).card +
      ((outsiderSet G v).filter (Bare G y)).card ≤
    s + 3 + (s-7) * (if y ∈ highSet G then 1 else 0) := by
  obtain ⟨hvy,hnb⟩ := (mem_filter.mp hy).2
  have cap := marked_neighbour_outsider_cap G hvy hnb
  have e : ((outsiderSet G v).filter (G.Adj y)) =
      ((G.neighborFinset y).filter fun x => x ≠ v ∧ ¬ G.Adj v x) := by
    ext x
    simp only [outsiderSet,mem_filter,mem_univ,true_and,mem_neighborFinset]
    tauto
  rw [← e] at cap
  have sub := card_le_card (show (outsiderSet G v).filter (Bare G y) ⊆
      (outsiderSet G v).filter (G.Adj y) from
    fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)
  have dy := hd y
  split
  · rw [mul_one]
    omega
  · next h =>
    have low : ¬ 6 ≤ bareDegree G y := fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
    have small : ((outsiderSet G v).filter (Bare G y)).card ≤ bareDegree G y :=
      card_le_card (filter_subset_filter (Bare G y) (subset_univ _))
    rw [mul_zero]
    omega

include hd hs in
theorem partial_contact_upper (S : Finset (Fin n)) (sub : S ⊆ outsiderSet G v) :
    (∑ x ∈ S, contactLambda2 G v x) ≤
      (s+3)*(G.degree v - bareDegree G v) + (s-7)*markedHighContacts G v +
      2 * ∑ y ∈ univ.filter (Bare G v), (S.filter (Bare G y)).card := by
  have swap (T U : Finset (Fin n)) (p : Fin n → Fin n → Prop) [DecidableRel p] :
      (∑ x ∈ T, (U.filter fun y => p y x).card) = ∑ y ∈ U, (T.filter (p y)).card := by
    simp_rw [card_filter]
    exact sum_comm
  have bare (x : Fin n) :
      rawBareCenters G v x = (univ.filter (Bare G v)).filter fun y => Bare G y x := by
    ext y
    simp only [rawBareCenters,mem_filter,mem_univ,true_and]
    have sym : Bare G x y ↔ Bare G y x :=
      ⟨fun h => ⟨h.1.symm,fun ⟨z,zy,zx⟩ => h.2 ⟨z,zx,zy⟩⟩,
       fun h => ⟨h.1.symm,fun ⟨z,zx,zy⟩ => h.2 ⟨z,zy,zx⟩⟩⟩
    rw [sym]
  have cost := sum_le_sum (s := markedNbrs G v) (marked_cost G hd hs v)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter] at cost
  have point (x : Fin n) (_ : x ∈ S) := (contactLambda2_le (G := G) v x).trans (sharp_raw_point G v x)
  refine (sum_le_sum point).trans ?_
  simp_rw [bare]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,swap _ _ (Bare G)]
  rw [add_assoc,add_comm,original_partition G v,Nat.add_sub_cancel_left,Nat.mul_comm (s+3)]
  apply Nat.add_le_add_right
  rw [← sum_add_distrib]
  refine (sum_le_sum_of_subset_of_nonneg sub (by intros; omega)).trans ?_
  unfold rawMarkedCenters
  rw [sum_add_distrib,swap _ _ G.Adj,swap _ _ (Bare G)]
  exact cost

include hd hs in
theorem lambda_high_raw :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ≤
      (s+3)*(G.degree v - bareDegree G v) + (s-7)*markedHighContacts G v +
      2 * ∑ y ∈ univ.filter (Bare G v), (bareDegree G y - 1) := by
  rw [cover_outsiders_eq_outsiderSet]
  refine (partial_contact_upper G hd hs v _ (Subset.refl _)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum ?_)) _)
  intro y hy
  have h := (mem_filter.mp hy).2
  have yv : Bare G y v := ⟨h.1.symm,fun ⟨z,zy,zv⟩ => h.2 ⟨z,zv,zy⟩⟩
  have sub : (outsiderSet G v).filter (Bare G y) ⊆ (univ.filter (Bare G y)).erase v := by
    intro x hx
    obtain ⟨ho,hb⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp ho).2.1,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,yv⟩)] at bound
  exact bound

include hd hs hK hv in
theorem lambda_high_clipped :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ≤
      (s+3)*(G.degree v - bareDegree G v) + (s-7)*markedHighContacts G v +
      4*(K-1-highBareContacts G v-markedHighContacts G v) +
      2 * ∑ y ∈ univ.filter (Bare G v), (bareDegree G y - highBareContacts G y) := by
  let O := outsiderSet G v
  let T := O ∩ highSet G
  have sub : T ⊆ O := inter_subset_left
  have high := sum_le_sum (s := T) (fun x _ => contactLambda2_le_four (G := G) v x)
  rw [sum_const,smul_eq_mul] at high
  have count : T.card + highBareContacts G v + markedHighContacts G v + 1 ≤ K :=
    high_contact_partition G hK v hv
  have low := partial_contact_upper G hd hs v (O \ T) sdiff_subset
  have bare (y : Fin n) (_ : y ∈ univ.filter (Bare G v)) :
      ((O \ T).filter (Bare G y)).card ≤ bareDegree G y - highBareContacts G y := by
    have small : (O \ T).filter (Bare G y) ⊆
        (univ.filter (Bare G y)) \ ((highSet G).filter (Bare G y)) := by
      intro x hx
      obtain ⟨ho,hb⟩ := mem_filter.mp hx
      obtain ⟨xo,xt⟩ := mem_sdiff.mp ho
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,
        fun he => xt (mem_inter.mpr ⟨xo,(mem_filter.mp he).1⟩)⟩
    have bound := card_le_card small
    rw [card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))] at bound
    exact bound
  have cost := sum_le_sum bare
  rw [cover_outsiders_eq_outsiderSet,← sum_sdiff sub]
  omega

#print axioms markedHighContacts_le
#print axioms high_contacts_le
#print axioms lambda_high_raw
#print axioms lambda_high_clipped
end Erdos151.Order67.G11
