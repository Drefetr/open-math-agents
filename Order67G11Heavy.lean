import Order67G11HeavyPoint

/-! Clip contacts on an arbitrary set D. Counting the resulting reduction
through the middle vertex y costs exactly r(y)·(1−r(y)) per vertex before
doubling, where r(y) is the number of bare neighbours of y in D. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n))
  (X : ∀ v, SharedRoot G v s) (D : Finset (Fin n))

noncomputable abbrev rawSupply (v : Fin n) : Nat :=
  2 * (∑ y ∈ univ.filter (Bare G v), (bareDegree G y-1)) +
    ∑ y ∈ markedNbrs G v, markedPrice G X y v

private theorem heavy_transfer (F : Fin n → Int) :
    (∑ v ∈ D, ∑ y ∈ univ.filter (Bare G v), F y) =
    ∑ y, Int.ofNat (bareInto G D y) * F y := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have flip (v : Fin n) : Bare G v y ↔ Bare G y v := ⟨low_bare_flip G,low_bare_flip G⟩
  simp_rw [flip]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

private theorem heavy_bare (v : Fin n) :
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
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s) (hs : s ≤ 13) :
    0 ≤ 4 * (D.card : Int) * ((D.card : Int) - 1) +
      ∑ v, ((if v ∈ D then (rawSupply G X v : Int) -
        (strongContactFloorAt n s (G.degree v) (bareDegree G v) : Int) -
        4 * Int.ofNat (bareInto G D v) else 0) +
        2 * Int.ofNat (bareInto G D v) * (1 - Int.ofNat (bareInto G D v))) := by
  let row := fun v => (rawSupply G X v : Int) -
    (strongContactFloorAt n s (G.degree v) (bareDegree G v) : Int) -
    4 * Int.ofNat (bareInto G D v)
  have aux (v : Fin n) (hv : v ∈ D) :
      0 ≤ row v + 4 * ((D.card : Int)-1) +
        2 * (∑ y ∈ univ.filter (Bare G v), (1 - Int.ofNat (bareInto G D y))) := by
    have h := Int.ofNat_le.mpr (heavy_point G D X v hv h4 cap hs)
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

end Erdos151.Order67.G11
