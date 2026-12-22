import Order67G11PairLeaf
import Order67G11Tide
import Order67G11Pointwise

/-! Only high bare contacts can lower the old degree weights when
deleting live vertices. Up to six such deletions the odd weight excludes
the bottom comparison edge count whenever its original sum exceeds 60. -/
namespace Erdos151.Order67.G11Core.Surge
open Finset SimpleGraph G11 G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}

theorem high_kept (hd : ∀ v, G.degree v ≤ 13) (keep : highSet G ⊆ R)
    {x} (hx : x ∈ live G R) : highSet G ⊆ R.erase x := by
  intro y hy
  refine mem_erase.mpr ⟨?_,keep hy⟩
  rintro rfl
  have := (mem_filter.mp hy).2
  have := live_low hd hx
  omega

theorem quiet_kept (sub : quiet G ⊆ R) {x} (hx : x ∈ live G R) :
    quiet G ⊆ R.erase x := by
  intro y hy
  refine mem_erase.mpr ⟨?_,sub hy⟩
  exact fun e => disjoint_left.mp (quiet_live_disjoint G R) (e ▸ hy) hx

theorem bare_bound (hd : ∀ v, G.degree v ≤ 13) (v) : bareDegree G v ≤ 13 := by
  have := original_partition G v
  have := hd v
  omega

theorem debit (keep : highSet G ⊆ R) : Pair.removed G R ≤ 5*Rᶜ.card := by
  have bound (v) (hv : v ∈ univ \ R) : highBareContacts G v ≤ 5 := by
    apply (highBareContacts_le G v).trans
    by_contra! many
    exact (mem_sdiff.mp hv).2 (keep (mem_filter.mpr ⟨mem_univ _,many⟩))
  have t := sum_le_sum bound
  rw [sum_const,smul_eq_mul,mul_comm] at t
  exact t

theorem order_eq {j : Nat} (count : Rᶜ.card = j) : R.card = 67-j := by
  have h := card_le_univ R
  rw [Fintype.card_fin] at h
  rw [card_compl,Fintype.card_fin] at count
  omega

theorem minimum {j E : Nat} (count : Rᶜ.card = j) (lo : 1 ≤ j) (hi : j ≤ 6)
    (fit : Pair.Fits G R E) : Tide.triangle j ≤ E := by
  obtain ⟨t,row,paid⟩ := TriangleSeven.seven_covered (by decide : 13 ≤ 13) fit.1
  have lookup : (TriangleSeven.sevenRow 13)[67-j]? = some (Tide.triangle j) := by
    interval_cases j <;> decide +kernel
  rw [order_eq count] at row
  rw [Option.some.inj (lookup.symm.trans row)]
  exact paid

set_option maxRecDepth 32000 in
private theorem odd_cut {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 6) :
    Pair.limit (67-j) (Tide.triangle j) .odd + 10*j ≤ 60 := by
  interval_cases j <;> decide +kernel

theorem plus_one (hd : ∀ v, G.degree v ≤ 13) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (keep : highSet G ⊆ R) (sub : quiet G ⊆ R) (done : live G R = ∅)
    {j : Nat} (count : Rᶜ.card = j) (lo : 1 ≤ j) (hi : j ≤ 6)
    (odd : 61 ≤ Pair.total G .odd) :
    12*(Tide.triangle j + 1) + leafWidth G R ≤
      3*residualW G R + 9*(stars G).card := by
  obtain ⟨E,fit,paid⟩ := Pair.leaf_fits G R keep (bare_bound hd) sub cap
    (good_of_live_empty h4 done)
  have base := minimum count lo hi fit
  rcases base.eq_or_lt with eq|lt
  · have line := fit.2 .odd
    rw [order_eq count,←eq,Pair.Shape.step] at line
    have left := debit keep
    rw [count] at left
    have := odd_cut lo hi
    omega
  omega

#print axioms plus_one
end Erdos151.Order67.G11Core.Surge
