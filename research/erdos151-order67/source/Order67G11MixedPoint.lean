import Order67G11LowPoint

/-! At a root v, separate the outsiders of high bare degree before counting
the remaining incidences. For every bare neighbour y of v, if v is low the
root itself also disappears from y's low bare-neighbour count. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)

theorem mixed_raw (v : Fin n) :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ≤
      2*(∑ y ∈ univ.filter (Bare G v), (bareDegree G y-1)) +
        ∑ y ∈ markedNbrs G v, markedPrice G X y v :=
  low_price_bound G X v

private theorem mixed_high_outsiders (hc : Erdos151.Order67.highCount G ≤ K) (v : Fin n) :
    (outsiderSet G v ∩ highSet G).card ≤
      K - (if 6 ≤ bareDegree G v then 1 else 0) - highBareContacts G v := by
  have out : outsiderSet G v ∩ highSet G =
      (highSet G).filter fun x => x ≠ v ∧ ¬ G.Adj v x := by
    ext x
    simp [outsiderSet,and_comm]
  have one : ((highSet G).filter (· = v)).card = (if 6 ≤ bareDegree G v then 1 else 0) := by
    rw [filter_eq']
    by_cases h : 6 ≤ bareDegree G v <;> simp [highSet,h]
  have bound : (outsiderSet G v ∩ highSet G).card + highBareContacts G v +
      (if 6 ≤ bareDegree G v then 1 else 0) ≤ (highSet G).card := by
    rw [out,← one]
    unfold highBareContacts
    simp only [card_filter,← sum_add_distrib]
    rw [show (highSet G).card = ∑ _v ∈ highSet G, 1 by simp]
    apply sum_le_sum
    intro y _
    by_cases h : Bare G v y
    · simp [h,h.1,h.1.ne.symm]
    · by_cases e : y=v
      · subst y; simp [h]
      · by_cases a : G.Adj v y <;> simp [h,e,a]
  have h : (highSet G).card ≤ K := hc
  omega

private theorem mixed_low_bare (v y : Fin n) :
    (((outsiderSet G v) \ highSet G).filter (Bare G y)).card ≤
      bareDegree G y - highBareContacts G y - (if bareDegree G v < 6 ∧ Bare G v y then 1 else 0) := by
  let B := univ.filter (Bare G y)
  let H := (highSet G).filter (Bare G y)
  let S := ((outsiderSet G v) \ highSet G).filter (Bare G y)
  have sub : S ⊆ B \ H := by
    intro x hx
    obtain ⟨ho,hb⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,fun h =>
      (mem_sdiff.mp ho).2 (mem_filter.mp h).1⟩
  have count : (B \ H).card = bareDegree G y - highBareContacts G y :=
    card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))
  rw [← count]
  split
  · next h =>
    have mem : v ∈ B \ H := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,low_bare_flip G h.2⟩,?_⟩
      exact fun bad => Nat.not_le.mpr h.1 (mem_filter.mp (mem_filter.mp bad).1).2
    have smaller : S ⊆ (B \ H).erase v := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2.1,sub hx⟩
    rw [← card_erase_of_mem mem]
    exact card_le_card smaller
  · exact card_le_card sub

private theorem mixed_marked_u (v y : Fin n) (hy : y ∈ markedNbrs G v) :
    2*bareDegree G y +
      ((outsiderSet G v).filter fun x => y ∈ contactUTarget G v x).card ≤ markedPrice G X y v := by
  have hv := low_marked_flip G hy
  let e : {x // x ∈ markedNbrs G y} := ⟨v,hv⟩
  let F := (X y).link
  have sub : ((outsiderSet G v).filter fun x => y ∈ contactUTarget G v x) ⊆
      (Fᶜ.neighborFinset e).image Subtype.val := by
    intro x hx
    obtain ⟨ho,hu⟩ := mem_filter.mp hx
    have ne := (mem_filter.mp ho).2.1
    obtain ⟨hc,z,hz,yz⟩ := mem_filter.mp hu
    obtain ⟨vy,xy⟩ := (mem_filter.mp hc).2
    obtain ⟨vz,xz⟩ := (mem_filter.mp hz).2
    let a : {x // x ∈ markedNbrs G y} := ⟨x,(common_witness_marked hc hz yz).2⟩
    let b : {x // x ∈ markedNbrs G y} :=
      ⟨z,mem_filter.mpr ⟨mem_univ _,yz,not_bare_of_common vy.symm vz⟩⟩
    refine mem_image.mpr ⟨a,(Fᶜ.mem_neighborFinset _ _).mpr
      ⟨fun h => ne (congrArg Subtype.val h.symm),?_⟩,rfl⟩
    have tri : F.CliqueFree 3 := (X y).tri.comap (X y).iso.toCopy.isContained
    exact fun ad => tri _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨ad,(X y).extendsG e b vz,(X y).extendsG a b xz⟩)
  have bound := (card_le_card sub).trans card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree,F.degree_compl,Fintype.card_coe] at bound
  unfold markedPrice
  rw [dif_pos hv]
  exact Nat.add_le_add_left bound _

private theorem mixed_low_sum (v : Fin n) :
    (∑ x ∈ outsiderSet G v \ highSet G, contactLambda2 G v x) ≤
      2*(∑ y ∈ univ.filter (Bare G v),
        (bareDegree G y-highBareContacts G y-(if bareDegree G v < 6 then 1 else 0))) +
      ∑ y ∈ markedNbrs G v, (markedPrice G X y v - 2*highBareContacts G y) := by
  let S := outsiderSet G v \ highSet G
  let U := fun y => ((outsiderSet G v).filter fun x => y ∈ contactUTarget G v x).card
  have b : (∑ x ∈ S, contactB G v x) =
      ∑ y ∈ G.neighborFinset v, (S.filter (Bare G y)).card := by
    unfold contactB
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [show Bare G x y ↔ Bare G y x from ⟨low_bare_flip G,low_bare_flip G⟩]
  have u : (∑ x ∈ S, contactU G v x) ≤ ∑ y ∈ markedNbrs G v, U y := by
    refine (sum_le_sum_of_subset_of_nonneg (show S ⊆ outsiderSet G v from sdiff_subset)
      (by intros; omega)).trans_eq ?_
    have e (x : Fin n) : contactU G v x =
        ((markedNbrs G v).filter fun y => y ∈ contactUTarget G v x).card := by
      rw [contactU_eq_target_card]
      congr 1
      ext y
      exact ⟨fun hy => mem_filter.mpr
        ⟨low_marked_flip G (contactU_witness_marked (mem_filter.mp hy).1 (mem_filter.mp hy).2).1,hy⟩,
        fun h => (mem_filter.mp h).2⟩
    simp_rw [e,U,card_filter]
    exact sum_comm
  have eB : (G.neighborFinset v).filter (Bare G v) = univ.filter (Bare G v) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
    exact and_iff_right_of_imp (fun h => h.1)
  have eM : (G.neighborFinset v).filter (fun y => ¬Bare G v y) = markedNbrs G v := by
    ext y
    simp [markedNbrs]
  rw [← sum_filter_add_sum_filter_not (G.neighborFinset v) (Bare G v),eB,eM] at b
  refine (sum_le_sum (fun x _ => contactLambda2_le (G := G) v x)).trans ?_
  rw [sum_add_distrib,← mul_sum,b,mul_add,add_assoc]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro y hy
    simpa only [(mem_filter.mp hy).2,and_true] using mixed_low_bare G v y
  · refine (Nat.add_le_add_left u _).trans ?_
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have ub := mixed_marked_u G X v y hy
    have bb := mixed_low_bare G v y
    have ht : highBareContacts G y ≤ bareDegree G y :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    dsimp only [S,U]
    omega

/-- Keep track of every unused unit in the clipped high-vertex count.
This is needed when some of the high vertices send no marked charge. -/
theorem mixed_clipped_remaining (hc : Erdos151.Order67.highCount G ≤ K) (v : Fin n) :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) +
      (∑ x ∈ outsiderSet G v ∩ highSet G, (4 - contactLambda2 G v x)) ≤
      4*(K-(if 6 ≤ bareDegree G v then 1 else 0)-highBareContacts G v) +
      2*(∑ y ∈ univ.filter (Bare G v),
        (bareDegree G y-highBareContacts G y-(if bareDegree G v < 6 then 1 else 0))) +
      ∑ y ∈ markedNbrs G v, (markedPrice G X y v - 2*highBareContacts G y) := by
  let O := outsiderSet G v
  let H := O ∩ highSet G
  have high : (∑ x ∈ H, contactLambda2 G v x) +
      (∑ x ∈ H, (4 - contactLambda2 G v x)) = 4 * H.card := by
    rw [← sum_add_distrib]
    have eq := sum_congr (s₁ := H) rfl
      (fun x _ => Nat.add_sub_of_le (contactLambda2_le_four (G := G) v x))
    rw [eq, sum_const, smul_eq_mul, Nat.mul_comm]
  have sub : H ⊆ O := inter_subset_left
  have e : O \ H = O \ highSet G := by
    ext x
    simp only [H,mem_sdiff,mem_inter]
    tauto
  rw [cover_outsiders_eq_outsiderSet,← sum_sdiff sub,e,add_assoc,high]
  have bound := Nat.mul_le_mul_left 4 (mixed_high_outsiders G hc v)
  have low := mixed_low_sum G X v
  rw [add_comm,add_assoc]
  exact Nat.add_le_add bound low

theorem mixed_clipped (hc : Erdos151.Order67.highCount G ≤ K) (v : Fin n) :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ≤
      4*(K-(if 6 ≤ bareDegree G v then 1 else 0)-highBareContacts G v) +
      2*(∑ y ∈ univ.filter (Bare G v),
        (bareDegree G y-highBareContacts G y-(if bareDegree G v < 6 then 1 else 0))) +
      ∑ y ∈ markedNbrs G v, (markedPrice G X y v - 2*highBareContacts G y) := by
  exact le_trans (Nat.le_add_right _ _) (mixed_clipped_remaining G X hc v)

#print axioms mixed_clipped_remaining
#print axioms mixed_raw
#print axioms mixed_clipped

end Erdos151.Order67.G11
