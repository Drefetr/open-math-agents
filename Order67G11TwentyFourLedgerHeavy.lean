import Order67G11TwentyFourLedgerSlack

/-! The extra lower bounds at pure vertices enter the heavy correction
as well as the local price. A pure source sends no marked charge. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph G12 Generalisation12.Luna Erdos151.Order67.G11.Pure
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (D : Finset (Fin 67))
    (X : ∀ v, SharedRoot G v 13)

private theorem bare_outside_le (v y : Fin 67) :
    ((outsiderSet G v \ D).filter (Bare G y)).card ≤ bareDegree G y - bareInto G D y := by
  let B := univ.filter (Bare G y)
  let H := D.filter (Bare G y)
  have count : (B \ H).card = bareDegree G y - bareInto G D y :=
    card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))
  rw [← count]
  exact card_le_card fun x hx =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,fun h =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp h).1⟩


theorem floor_marked {d b : Nat} (ne : d ≠ b) :
    floor d b = strongContactFloorAt 67 13 d b := by
  unfold floor
  split
  · omega
  split
  · omega
  rfl

private theorem heavy_floor (v : Fin 67) (hv : v ∈ D)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hL : floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    floor (G.degree v) (bareDegree G v) ≤
      4 * (D.card - 1 - bareInto G D v) +
      2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y - bareInto G D y)) +
      ∑ y ∈ markedNbrs G v, markedPrice G X y v := by
  by_cases eq : G.degree v = bareDegree G v
  case neg =>
    rw [floor_marked eq]
    exact heavy_point G D X v hv h4 cap le_rfl
  let T := outsiderSet G v \ D
  let H := outsiderSet G v ∩ D
  have sub : H ⊆ outsiderSet G v := inter_subset_left
  have e : outsiderSet G v \ H = T := by ext; simp [T,H]
  rw [cover_outsiders_eq_outsiderSet,← sum_sdiff sub,e,add_comm] at hL
  refine hL.trans (le_trans (Nat.add_le_add ?_ ?_) (Nat.le_add_right _ _))
  · have high := sum_le_sum (s := H) (fun x _ => contactLambda2_le_four (G := G) v x)
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at high
    have bound := subset_outsiders G D v hv
    exact high.trans (Nat.mul_le_mul_left _ (show H.card ≤ D.card-1-bareInto G D v by
      unfold H
      omega))
  · have point (x) : contactLambda2 G v x ≤ 2 * contactB G v x := by
      have emp : contactUTarget G v x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨u,z,w,yz⟩ := mem_filter.mp hy
        exact (all_bare G eq y (mem_filter.mp u).2.1).2
          ⟨z,(mem_filter.mp w).2.1.symm,yz.symm⟩
      simpa only [contactU_eq_target_card,emp,card_empty,Nat.add_zero] using
        (contactLambda2_le (G := G) v x)
    have nb : G.neighborFinset v = univ.filter (Bare G v) := by
      ext y
      simp only [mem_neighborFinset,mem_filter,mem_univ,true_and]
      exact ⟨all_bare G eq y,fun h => h.1⟩
    refine (sum_le_sum (s := T) (fun x _ => point x)).trans ?_
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    unfold contactB
    rw [nb]
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    simp_rw [show ∀ x, Bare G x y ↔ Bare G y x from fun x => ⟨low_bare_flip G,low_bare_flip G⟩]
    rw [← card_filter]
    exact bare_outside_le G D v y

private theorem heavy_transfer (F : Fin 67 → Int) :
    (∑ v ∈ D, ∑ y ∈ univ.filter (Bare G v), F y) =
    ∑ y, Int.ofNat (bareInto G D y) * F y := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have flip (v : Fin 67) : Bare G v y ↔ Bare G y v := ⟨low_bare_flip G,low_bare_flip G⟩
  simp_rw [flip]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

private theorem heavy_bare (v : Fin 67) :
    (∑ y ∈ univ.filter (Bare G v), ((bareDegree G y - bareInto G D y : Nat) : Int)) =
      (∑ y ∈ univ.filter (Bare G v), ((bareDegree G y - 1 : Nat) : Int)) +
      ∑ y ∈ univ.filter (Bare G v), (1 - (bareInto G D y : Int)) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have pos : 1 ≤ bareDegree G y := card_pos.mpr
    ⟨v,mem_filter.mpr ⟨mem_univ _,low_bare_flip G (mem_filter.mp hy).2⟩⟩
  rw [Nat.cast_sub (bareInto_le G D y),Nat.cast_sub pos]
  omega

theorem heavy_bonus_nonneg (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (floorOK : ∀ v, floor (G.degree v) (bareDegree G v) ≤
      ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    0 ≤ 4 * (D.card : Int) * ((D.card : Int) - 1) +
      ∑ v, ((if v ∈ D then (rawSupply G X v : Int) -
        (floor (G.degree v) (bareDegree G v) : Int) -
        4 * Int.ofNat (bareInto G D v) else 0) +
        2 * Int.ofNat (bareInto G D v) * (1 - Int.ofNat (bareInto G D v))) := by
  let row := fun v => (rawSupply G X v : Int) -
    (floor (G.degree v) (bareDegree G v) : Int) -
    4 * Int.ofNat (bareInto G D v)
  have aux (v : Fin 67) (hv : v ∈ D) :
      0 ≤ row v + 4 * ((D.card : Int)-1) +
        2 * (∑ y ∈ univ.filter (Bare G v), (1 - Int.ofNat (bareInto G D y))) := by
    have h := Int.ofNat_le.mpr (heavy_floor G D X v hv h4 cap (floorOK v))
    have bound := subset_outsiders G D v hv
    simp only [row,rawSupply,Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sum] at h ⊢
    rw [Nat.cast_sub (show bareInto G D v ≤ D.card-1 by omega),
      Nat.cast_sub (show 1 ≤ D.card by omega),heavy_bare] at h
    omega
  have total := sum_nonneg aux
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    heavy_transfer G D (fun y => 1 - Int.ofNat (bareInto G D y))] at total
  change 0 ≤ _ + ∑ v, ((if v ∈ D then row v else 0) + _)
  rw [sum_add_distrib,← sum_filter,show univ.filter (· ∈ D) = D by ext; simp]
  simp_rw [mul_assoc (2 : Int)]
  rw [← mul_sum]
  linarith only [total]


#print axioms heavy_bonus_nonneg
end Erdos151.Order67.G11.TwentyFour
