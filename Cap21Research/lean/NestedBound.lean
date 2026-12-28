import NestedChild

namespace Erdos151.Cap21.Nested
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

def cost (c : Data) (m d : ℕ) : ℤ :=
  256*(2*((d:ℤ)*d + flo20 (m-d-1)) - m*(d:ℤ)) - 2*c.slack d +
    2*((m-d-1:ℕ)*c.pay d + c.rate d*d*((d:ℤ)-1))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {m : ℕ} {c : Data}

theorem comparison (ok : Valid c m)
    (size : S.card = m) (tf : G.CliqueFree 3)
    (sup : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 21) :
    (∑ x ∈ S, cost c m (graphDegree G x)) ≤ 0 := by
  let d := graphDegree G
  let v (x) := outer G S x
  let j (x y) := graphDegree (restrict G (v x)) y
  have info (x) (hx : x ∈ S) := reduce size tf sup cap hx
  have step (x) (hx : x ∈ S) :
      256*(∑ y ∈ S.filter (G.Adj x), (d y : ℤ)) +
        (256*(flo20 (m-d x-1) : ℤ) - c.slack (d x)) +
        (∑ y ∈ v x, c.fee (j x y)) ≤ 256*graphEdgeCount G := by
    obtain ⟨dc,_,sz,t,ci,eq⟩ := info x hx
    have h := child_bound ok dc sz t (fun _ _ e => e.2) ci
    dsimp only [d,v,j]
    omega
  have col (y) (hy : y ∈ S) :
      ((m-d y-1 : ℕ):ℤ)*c.pay (d y) + c.rate (d y) *
       (∑ z ∈ S.filter (G.Adj y), ((d z : ℤ) - 1)) ≤
      ∑ x ∈ v y, c.fee (j x y) := by
    have pt (x) (hx : x ∈ v y) :
        c.pay (d y) + c.rate (d y)*((d y:ℤ)-j x y) ≤ c.fee (j x y) := by
      obtain ⟨_,_,sz,t,ci,_⟩ := info x (mem_outer.mp hx).1
      have yx : y ∈ v x := mem_outer.mpr ⟨hy,Ne.symm (mem_outer.mp hx).2.1,
        fun e => (mem_outer.mp hx).2.2 e.symm⟩
      have jd := (reduce sz t (fun _ _ e => e.2) ci yx).1
      apply ok.price _ (info y hy).1 _ jd
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1⟩
    have rows := Finset.sum_le_sum pt
    dsimp only [v,j,d] at *
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,(info y hy).2.2.1,
      ← Finset.mul_sum,lost_sum sup tf hy] at rows
    exact rows
  have lower := Finset.sum_le_sum (s:=S) col
  rw [Finset.sum_add_distrib,show (∑ y ∈ S, ∑ x ∈ v y, c.fee (j x y)) =
    ∑ x ∈ S, ∑ y ∈ v x, c.fee (j x y) from (outer_comm (G:=G)
      (S:=S) (fun x y => c.fee (j x y))).symm] at lower
  have rev := reverse_charge sup c.rate fun x hx y hy => ok.anti _ (info x hx).1 _ (info y hy).1
  have main := Finset.sum_le_sum (s:=S) step
  have sq : (∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), (d y:ℤ)) = ∑ x ∈ S, (d x:ℤ)*d x := by
    rw [swap_sum G.Adj G.adj_comm S (fun _ y => (d y:ℤ))]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const,nsmul_eq_mul,card_neigh sup]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    sq,Finset.sum_const,nsmul_eq_mul,size] at main
  dsimp only [d] at main lower
  simp only [cost, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,deg_sum sup]
  linarith only [main,lower,rev]

#print axioms comparison
end
end Erdos151.Cap21.Nested
