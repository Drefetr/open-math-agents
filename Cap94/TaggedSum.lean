import Cap94.Deficiency
import Cap94.TaggedPrices

/-!
# Summing a supporting inequality on the tagged rows

The number of neighbours in S lies between zero and d. The row
inequality is affine in that number, so only those two endpoints
are checked.
-/

namespace Erdos151.GeneralLower.PaidDeletion.Tagged

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n C m : ℕ} {P S T : Finset (Fin n)} {F : SimpleGraph (Fin n)} {x : Fin n}


def flag (S : Finset (Fin n)) (u : Fin n) : ℤ := if u ∈ S then 1 else 0

theorem balance_interp {a d i m k rhs : ℤ} {x y : Rate} {o : Row}
    (lo : 0 ≤ a) (hi : a ≤ d)
    (first : rhs ≤ m*balance x y o m d 0 i k)
    (last : rhs ≤ m*balance x y o m d d i k) :
    rhs ≤ m*balance x y o m d a i k := by
  by_cases pos : 0 < d
  · have combined := add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left last lo)
    apply (mul_le_mul_iff_right₀ pos).mp
    unfold balance at combined ⊢
    linarith only [combined]
  rw [show a = 0 by omega]
  exact first

def piece (f : Seed) (C : ℕ) (o : Row) (b : Layer) (F : SimpleGraph (Fin n))
    (P : Finset (Fin n)) (x : Fin n) :=
  blended f b o.r (C-1) (child F P x).card

theorem balance_row {f : Seed} {l b : Layer} (check : test f C P.card l b = true)
    (tf : F.CliqueFree 3) (bound : Bounded F P C) (inc : S ⊆ P) (hx : x ∈ P) :
    let o := l.get P.card
    2 * (o.z - o.w*f C P.card) ≤
      (P.card : ℤ) * balance l.rate b.rate o P.card (into F P x) (into F S x)
        (flag S x) (piece f C o b F P x) := by
  let d := (P.filter (F.Adj x)).card
  have facts := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 d
    (List.mem_range.mpr (Nat.lt_succ_of_le (degree_bound tf bound x)))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨⟨⟨p,q⟩,u⟩,v⟩ := facts
  have size : (child F P x).card = P.card-d-1 := by
    have := child_size F hx
    unfold d
    omega
  have eq : into F P x = (d : ℤ) := into_card F P x
  dsimp only [piece]
  rw [size]
  apply balance_interp (into_nonneg F S x) (into_mono F inc x)
  · rw [eq,flag]
    split
    · exact u
    · exact p
  · rw [eq,flag]
    split
    · exact v
    · exact q

def square (F : SimpleGraph (Fin n)) (P S : Finset (Fin n)) :=
  ∑ x ∈ S, into F P x * into F P x

def product (F : SimpleGraph (Fin n)) (P S T : Finset (Fin n)) :=
  ∑ x ∈ T, into F P x * into F S x

/-- The total of the affine right sides, regrouped by graph sums. -/
def aggregate (u v : Rate) (o : Row) (F : SimpleGraph (Fin n)) (P S : Finset (Fin n))
    (K : ℤ) :=
  let m := (P.card : ℤ)
  let L := cutMass F S P
  2*(o.r*square F P P+K+v.c*product F P S P) - (m*o.r-u.p+o.w)*mass F P - 2*o.h*L +
  2*(v.b*((m-1)*S.card-L) + v.c*(square F P S - m*L) +
    v.t*(2*product F P S S-m*mass F S) - u.b*S.card + (u.c+o.h)*L+u.t*mass F S)

theorem balance_sum (u v : Rate) (o : Row) (k : Fin n → ℤ) (F : SimpleGraph (Fin n))
    (inc : S ⊆ P) :
    (∑ x ∈ P, balance u v o P.card (into F P x) (into F S x) (flag S x) (k x)) =
      aggregate u v o F P S (∑ x ∈ P, k x) := by
  have swap : (∑ x ∈ P, into F S x) = ∑ x ∈ S, into F P x := by
    unfold into
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      simp only [incidence,F.adj_comm y x]
  have rewriteRow (d a b z : ℤ) :
      balance u v o P.card d a b z =
        2*(o.r*(d*d)+z+v.c*(d*a)) - ((P.card : ℤ)*o.r-u.p+o.w)*d - (2*o.h)*a +
        b*(2*(v.b*((P.card : ℤ)-1-d)+v.c*(d*d-(P.card : ℤ)*d)+
          v.t*(2*(d*a)-(P.card : ℤ)*a) - u.b + (u.c+o.h)*d+u.t*a)) := by
    unfold balance
    ring
  simp only [rewriteRow,flag,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_mem,inter_eq_right.mpr inc,← mul_sum,sum_const,nsmul_eq_mul,swap,
    aggregate,mass,cutMass,square,product]
  ring

theorem aggregate_bound {f : Seed} {l b : Layer} (check : test f C P.card l b = true)
    (tf : F.CliqueFree 3) (bound : Bounded F P C) (inc : S ⊆ P) :
    let o := l.get P.card
    2 * (o.z - o.w*f C P.card) ≤
      aggregate l.rate b.rate o F P S (∑ x ∈ P, piece f C o b F P x) := by
  have all := sum_le_sum fun x (hx : x ∈ P) => balance_row check tf bound inc hx
  rw [sum_const,nsmul_eq_mul,← mul_sum,balance_sum _ _ _ _ _ inc] at all
  have hp := (of_decide_eq_true (Bool.and_eq_true_iff.mp check).1).2.2.1
  exact (mul_le_mul_iff_right₀ (show (0 : ℤ) < P.card by omega)).mp all

end
end Erdos151.GeneralLower.PaidDeletion.Tagged
