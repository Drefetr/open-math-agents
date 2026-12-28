import NestedLoss

/-! A price for keeping a vertex in a cap-20 child graph. -/
namespace Erdos151.Cap21.Nested
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap20 (flo19 floor19)
open scoped Classical
noncomputable section

structure Data where
  a : ℕ → ℤ
  b : ℕ → ℤ
  slack : ℕ → ℤ
  fee : ℕ → ℤ
  pay : ℕ → ℤ
  rate : ℕ → ℤ

def ValidChild (c : Data) (m i : ℕ) : Prop :=
  let l := m-i-1
  160 ≤ l ∨
    (0 < 4*(l:ℤ)-2*c.a i ∧
    (4*(l:ℤ)-2*c.a i)*(256*(flo20 l:ℤ)-c.slack i) ≤ 256*l*c.b i ∧
    ∀ j : ℕ, j ≤ 20 →
      (4*(l:ℤ)-2*c.a i)*c.fee j ≤ 256*(4*((j:ℤ)*j+flo19 (l-j-1))-c.a i*j-c.b i))

structure Valid (c : Data) (m : ℕ) : Prop where
  size : m ≤ 173
  step : ∀ i, i ≤ 21 → ValidChild c m i
  anti : ∀ d, d ≤ 21 → ∀ e, e ≤ 21 → d ≤ e → c.rate e ≤ c.rate d
  price : ∀ d, d ≤ 21 → ∀ j, j ≤ 20 → j ≤ d →
    c.pay d + c.rate d*((d:ℤ)-j) ≤ c.fee j

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {m i : ℕ} {c : Data}

theorem child_bound (ok : Valid c m) (hi : i ≤ 21)
    (size : S.card = m-i-1) (tf : G.CliqueFree 3)
    (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 20) :
    256*(flo20 (m-i-1) : ℤ) - c.slack i + (∑ y ∈ S, c.fee (graphDegree G y)) ≤
      256 * graphEdgeCount G := by
  let l := m-i-1
  let f (j : ℕ) := flo19 (l-j-1)
  let d (y) := (graphDegree G y : ℤ)
  have floor (j : ℕ) (_ : j ≤ 20) (_ : j < l) :
      ComparisonEdgeFloor (N:=n) (20-1) (l-j-1) (f j) := floor19 _
  have bound (y) (hy : y ∈ S) := (comparison_closed_charge size tf sup cap hy floor).1
  rcases ok.step i hi with big | ⟨pos,inter,step⟩
  · have h := floor20 (m-i-1) S G size tf sup cap
    have edge : (100000 : ℤ) ≤ graphEdgeCount G := by
      simp only [flo20,if_neg (not_lt.mpr big)] at h
      unfold graphEdgeCount
      exact_mod_cast h
    have sum := Finset.sum_le_sum (s:=S) (fun y hy => (Nat.cast_le (α:=ℤ)).mpr (bound y hy))
    rw [deg_sum sup,sum_const,nsmul_eq_mul,size] at sum
    have := ok.size
    omega
  let g (y) := d y*d y + f (graphDegree G y)
  have total : (∑ y ∈ S, g y) ≤ (l : ℤ)*graphEdgeCount G := by
    have t := comparison_supporting_line_with_bonus (slope:=0) (intercept:=0)
      size tf sup cap floor g (by intros; simp [g,d])
    simpa only [zero_mul,mul_zero,add_zero,zero_add] using t
  let z := 4*(l:ℤ)-2*c.a i
  have h : z*(∑ y ∈ S, c.fee (graphDegree G y)) ≤
      256*(4*(∑ y ∈ S, g y)-c.a i*(2*graphEdgeCount G)-(l:ℤ)*c.b i) := by
    have t : (∑ y ∈ S, z*c.fee (graphDegree G y)) ≤
        ∑ y ∈ S, 256*(4*g y-c.a i*d y-c.b i) :=
      Finset.sum_le_sum fun y hy => step _ (bound y hy)
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,size,d,deg_sum sup] at t
    exact t
  apply le_of_mul_le_mul_left _ (show 0 < z from pos)
  change z*(256*(flo20 l:ℤ)-c.slack i) ≤ 256*l*c.b i at inter
  change z*(256*(flo20 l:ℤ)-c.slack i + _) ≤ _
  rw [mul_add]
  refine (add_le_add inter h).trans ?_
  dsimp only [z]
  linarith only [total]

#print axioms child_bound
end
end Erdos151.Cap21.Nested
