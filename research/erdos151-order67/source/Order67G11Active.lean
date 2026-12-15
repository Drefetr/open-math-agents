import Order67G11HeavyPoint

/-! An internal marked degree of eight forces almost all marked contacts
through the active set. The internal edge count gives at least two
units of degree above eight when any one vertex has degree nine. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))

noncomputable def internalMarked (v : Fin n) : Nat := (markedNbrs G v ∩ A).card

private theorem internal_filter (v : Fin n) :
    markedNbrs G v ∩ A = A.filter fun y => y ∈ markedNbrs G v := by
  ext
  simp [and_comm]

private theorem active_excess
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (large : ∃ v ∈ A, 9 ≤ (markedNbrs G v ∩ A).card) :
    2 ≤ ∑ v ∈ A, (internalMarked G A v - 8) := by
  let edge (v y : Fin n) := if y ∈ markedNbrs G v ∧ v < y then 1 else 0
  have split (v : Fin n) : internalMarked G A v =
      ∑ y ∈ A, (edge v y + edge y v) := by
    rw [internalMarked,internal_filter,card_filter]
    apply sum_congr rfl
    intro y _
    have flip : v ∈ markedNbrs G y ↔ y ∈ markedNbrs G v :=
      ⟨low_marked_flip G,low_marked_flip G⟩
    by_cases hy : y ∈ markedNbrs G v
    · have ne := (mem_filter.mp hy).2.1.ne
      rcases lt_or_gt_of_ne ne with h|h
      · simp [edge,flip,hy,h,not_lt_of_ge h.le]
      · simp [edge,flip,hy,h,not_lt_of_ge h.le]
    · simp [edge,flip,hy]
  have parity : (∑ v ∈ A, internalMarked G A v) = 2 * ∑ v ∈ A, ∑ y ∈ A, edge v y := by
    simp_rw [split,sum_add_distrib]
    rw [two_mul, sum_comm (s := A) (t := A) (f := fun v y => edge y v)]
  obtain ⟨v,hv,h9⟩ := large
  have strict : (∑ _ ∈ A, 8) < ∑ y ∈ A, internalMarked G A y :=
    sum_lt_sum (fun y hy => hA y hy) ⟨v,hv,h9⟩
  have add : (∑ y ∈ A, (internalMarked G A y - 8)) + (∑ _ ∈ A, 8) =
      ∑ y ∈ A, internalMarked G A y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y hy => Nat.sub_add_cancel (hA y hy)
  rw [sum_const,smul_eq_mul] at add strict
  omega

private theorem active_exchange (F : Fin n → Nat) :
    (∑ v ∈ A, ∑ y ∈ markedNbrs G v ∩ A,F y) =
      ∑ y ∈ A, internalMarked G A y * F y := by
  simp_rw [internal_filter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have flip (v : Fin n) : y ∈ markedNbrs G v ↔ v ∈ markedNbrs G y :=
    ⟨low_marked_flip G,low_marked_flip G⟩
  simp_rw [flip]
  rw [← sum_filter,sum_const,smul_eq_mul,internalMarked,internal_filter]

private theorem external_count (y : Fin n) :
    (markedNbrs G y \ A).card = G.degree y - bareDegree G y - internalMarked G A y := by
  rw [card_sdiff,inter_comm,original_partition,Nat.add_sub_cancel_left]
  rfl

private theorem via_subset (v y : Fin n) :
    ((outsiderSet G v \ A).filter fun x => y ∈ contactUTarget G v x) ⊆
      markedNbrs G y \ A := by
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr
    ⟨(contactU_witness_marked (mem_filter.mp hy).1 (mem_filter.mp hy).2).2,(mem_sdiff.mp hx).2⟩

private theorem via_small (hd : ∀ y, G.degree y ≤ 13)
    (v y : Fin n) (hy : y ∈ markedNbrs G v) : 2 * bareDegree G y + viaOutside G A v y ≤ 22 := by
  let S := (outsiderSet G v \ A).filter fun x => y ∈ contactUTarget G v x
  have sub : S ⊆ markedNbrs G y := (via_subset G A v y).trans sdiff_subset
  obtain ⟨vy,nb⟩ := (mem_filter.mp hy).2
  obtain ⟨z,zv,zy⟩ : ∃ z, G.Adj z v ∧ G.Adj z y :=
    Classical.byContradiction (fun no => nb ⟨vy,no⟩)
  have hm : z ∈ markedNbrs G y := mem_filter.mpr
    ⟨mem_univ _,zy.symm,fun h => h.2 ⟨v,vy,zv.symm⟩⟩
  have zS : z ∉ S := fun h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2.2 zv.symm
  have vS : v ∉ insert z S := by
    refine fun h => (mem_filter.mp (mem_sdiff.mp
      (mem_filter.mp ((mem_insert.mp h).resolve_left zv.ne.symm)).1).1).2.1 rfl
  have bound := card_le_card (insert_subset (low_marked_flip G hy) (insert_subset hm sub))
  rw [card_insert_of_notMem vS,card_insert_of_notMem zS] at bound
  have := original_partition G y
  have := hd y
  change 2 * bareDegree G y + S.card ≤ 22
  omega

private theorem active_charge_sum (hd : ∀ y, G.degree y ≤ 13) :
    (∑ v ∈ A, ∑ y ∈ markedNbrs G v, (2 * bareDegree G y + viaOutside G A v y)) ≤
      ∑ y ∈ A, (internalMarked G A y *
        (2 * bareDegree G y + (G.degree y - bareDegree G y - internalMarked G A y)) +
        22 * (G.degree y - bareDegree G y - internalMarked G A y)) := by
  rw [sum_add_distrib,← active_exchange,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  let M := markedNbrs G v
  have sub : M ∩ A ⊆ M := inter_subset_left
  have trim : M \ (M ∩ A) = M \ A := by ext; simp
  rw [← sum_sdiff sub,trim,add_comm]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro y _
    rw [← external_count]
    exact Nat.add_le_add_left (card_le_card (via_subset G A v y)) _
  · have bound := sum_le_sum (s := M \ A)
      (fun y hy => via_small G A hd v y (mem_sdiff.mp hy).1)
    rw [sum_const,smul_eq_mul,Nat.mul_comm,external_count] at bound
    exact bound

private theorem active_outsiders (v : Fin n) (hv : v ∈ A) :
    (outsiderSet G v ∩ A).card + internalMarked G A v + 1 ≤ A.card := by
  have out : outsiderSet G v ∩ A = A.filter fun x => x ≠ v ∧ ¬ G.Adj v x := by
    ext
    simp [outsiderSet,and_comm]
  have one : (A.filter (· = v)).card = 1 := by simp [filter_eq',hv]
  rw [out,← one,internalMarked,internal_filter]
  simp only [card_filter,← sum_add_distrib]
  rw [show A.card = ∑ _v ∈ A, 1 by simp]
  apply sum_le_sum
  intro y _
  by_cases h : y ∈ markedNbrs G v
  · have ad := (mem_filter.mp h).2.1
    simp [h,ad,ad.ne.symm]
  · by_cases m : y=v
    · subst y; simp [h]
    · by_cases a : G.Adj v y <;> simp [h,m,a]

private theorem active_bare (v y : Fin n) (hy : y ∈ univ.filter (Bare G v)) :
    ((outsiderSet G v \ A).filter (Bare G y)).card ≤ bareDegree G y - 1 := by
  have yv := low_bare_flip G (mem_filter.mp hy).2
  have cut : (outsiderSet G v \ A).filter (Bare G y) ⊆
      (univ.filter (Bare G y)).erase v := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2.1,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩
  have bound := card_le_card cut
  rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,yv⟩)] at bound
  exact bound

private theorem active_capacity (d h b R : Nat)
    (h8 : 8 ≤ d) (le : d ≤ h) (bound : b+h ≤ 13) (order : d < R) :
    4*(R-1-d) + (d*(2*b + (h-d)) + 22*(h-d)) + 25*(d-8) ≤
      8*(2*b+h-8) + 22*(h-8) + 4*(R-9) := by
  by_cases eq : d = 8
  · subst d
    rw [show 2*b+h-8=2*b+(h-8) by omega]
    omega
  have pay : 2*b+(h-d) ≤ 9 := by omega
  rw [show 2*b+h-8=2*b+(h-d)+(d-8) by omega,show h-8=h-d+(d-8) by omega,
    show R-9=R-1-d+(d-8) by omega]
  have split : d=8+(d-8) := by omega
  nlinarith only [Nat.mul_le_mul_right (d-8) pay,
    congrArg (fun t => t*(2*b+(h-d))) split]

theorem active_bonus_nonneg (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (large : ∃ v ∈ A, 9 ≤ (markedNbrs G v ∩ A).card) :
    0 ≤ 4 * (A.card : Int) * ((A.card : Int) - 9) - 50 +
      ∑ v, if v ∈ A then
        Int.ofNat (2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y - 1)) +
          8 * (2 * bareDegree G v + (G.degree v - bareDegree G v) - 8) +
          22 * (G.degree v - bareDegree G v - 8)) -
        (strongContactFloorAt n s (G.degree v) (bareDegree G v) : Int) else 0 := by
  have hd (y : Fin n) : G.degree y ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)).trans hs
  let L := fun v => strongContactFloorAt n s (G.degree v) (bareDegree G v)
  let B := fun v => 2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y - 1))
  let h := fun v => G.degree v - bareDegree G v
  let m := fun v => internalMarked G A v
  let Y := fun v => ∑ y ∈ markedNbrs G v, (2 * bareDegree G y + viaOutside G A v y)
  let Z := fun v => m v * (2 * bareDegree G v + (h v - m v)) + 22 * (h v - m v)
  let pay := fun v => B v + 8 * (2 * bareDegree G v + h v - 8) + 22 * (h v - 8)
  have floor (v : Fin n) (hv : v ∈ A) : L v ≤ 4 * (A.card - 1 - m v) + B v + Y v := by
    refine (charge_subset G A v h4 cap hs).trans
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
        (Nat.mul_le_mul_left _ (sum_le_sum fun y hy => active_bare G A v y hy))) _)
    have := active_outsiders G A v hv
    dsimp only [m]
    omega
  have step (v : Fin n) (hv : v ∈ A) :
      (4 * (A.card - 1 - m v) + B v) + Z v + 25 * (m v - 8) ≤
        pay v + 4 * (A.card - 9) := by
    have small : m v ≤ h v := by
      dsimp only [h]
      rw [original_partition,Nat.add_sub_cancel_left]
      exact card_le_card inter_subset_left
    have order : m v < A.card := by
      dsimp only [m]
      have := active_outsiders G A v hv
      omega
    have total : bareDegree G v + h v ≤ 13 := by
      dsimp only [h]
      have := original_partition G v
      have := hd v
      omega
    have use := active_capacity _ _ _ _ (show 8 ≤ m v from hA v hv) small total order
    dsimp only [pay,Z]
    omega
  have inc : (∑ v ∈ A, Y v) ≤ ∑ v ∈ A, Z v := active_charge_sum G A hd
  have gap : 2 ≤ ∑ v ∈ A, (m v - 8) := active_excess G A hA large
  have lo := sum_le_sum floor
  have hi := sum_le_sum step
  rw [sum_add_distrib] at lo
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hi
  conv_rhs at hi =>
    rw [sum_add_distrib,sum_const,smul_eq_mul]
  have all : (∑ v ∈ A,L v) + 50 ≤ (∑ v ∈ A,pay v) + A.card * (4 * (A.card - 9)) := by
    omega
  obtain ⟨v,hv,largeV⟩ := large
  have nine : 9 ≤ A.card := largeV.trans (card_le_card inter_subset_right)
  have result := Int.ofNat_le.mpr all
  change 0 ≤ _ + ∑ v, if v ∈ A then Int.ofNat (pay v) - (L v : Int) else 0
  rw [← sum_filter,show univ.filter (· ∈ A) = A by ext; simp,sum_sub_distrib]
  simp only [Int.ofNat_eq_natCast,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_sub nine] at result ⊢
  linarith only [result]

#print axioms active_bonus_nonneg

end Erdos151.Order67.G11
