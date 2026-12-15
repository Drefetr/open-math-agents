import Order67G11PoolBoxes
import Order67G11PoolPath
import Order67G11TriangleSevenCoverage

/-! Substitute the two actual deletion paths into the checked inequalities.
When the dense population is large, the first path suffices. -/
namespace Erdos151.Order67.G11Core
open Finset G11 G11.TriangleSeven

namespace PoolScan

variable {W t E u δ i j : Nat}

private theorem lookup {z : Nat} (hi : 1 ≤ i) (hi' : i ≤ 7)
    (row : (sevenRow 13)[67-i]? = some z) : triangle i = z := by
  have eq : (sevenRow 13)[67-i]? = some (triangle i) := by
    interval_cases i <;> decide +kernel
  exact Option.some.inj (eq.symm.trans row)

private theorem paid_eq (j r t u E δ k : Nat) :
    paid j r (t+E) t u E E δ k =
      ∑ i ∈ range k, stepPrice r 20 t u E δ j i := by
  induction k with
  | zero => simp [paid]
  | succ p ih =>
    rw [paid,ih,sum_range_succ]
    rfl

private theorem use_scan {short : Bool} (hi : 1 ≤ i) (hi' : i ≤ 7) (hj : j ≤ 3)
    (ok : short = true → 0 < j) : check i j short 22 (first j) = true := by
  have h := List.all_eq_true.mp verified (i-1) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at v
  cases short
  · exact v.1
  · exact v.2.resolve_left (Nat.ne_of_gt (ok rfl))

theorem from_paths (he : 2 ≤ E) (hu : u ≤ E) (ut : u ≤ t) (eu : E ≤ 5*u) (ed : E ≤ δ)
    (dt : δ ≤ 5*t) (pop : t ≤ 46) (ht : t+E ≤ 77)
    (hi : 1 ≤ i) (ti : 20+(i-1) ≤ t) (ri : 22+9*(i-1) ≤ t+E)
    (pi : 98+76*(i-1) ≤ 4*(t+E)+5*E) (wi : weight i 0 (t+E) t u E E δ ≤ W)
    (hj : j = 0 ↔ 18 ≤ u) (tj : 20+3*(j-1) ≤ t) (rj : 22+19*(j-1) ≤ t+E)
    (pj : 108+87*(j-1)+E ≤ 5*(t+E)) (wj : weight j 2 (t+E) t u E E δ ≤ W) :
    Cases W (t+E) E u δ := by
  let short := decide (0 < j ∧ t+E ≤ 30+19*(j-1))
  have c : Constraints W t E u δ i j short := by
    refine ⟨hu,eu,ed,pop,?_,?_,?_,pi,pj,wi,wj⟩
    · unfold size
      omega
    · simp only [minT,short,Bool.or_eq_true,decide_eq_true_eq]
      split <;> omega
    · simp only [capT,short,decide_eq_true_eq]
      split <;> omega
  have h : Inside (first j) j E u δ := by
    unfold Inside first
    split <;> dsimp only <;> omega
  exact check_sound c 22 h (use_scan hi (by omega) (by omega) (by
    simp only [short,decide_eq_true_eq]
    omega))

theorem reduce (he : 2 ≤ E) (hu : u ≤ E) (ut : u ≤ t) (eu : E ≤ 5*u) (ed : E ≤ δ)
    (dt : δ ≤ 5*t) (pop : t ≤ 46) (ht : t+E ≤ 77)
    (all : PoolLower (sevenRow 13) 67 20 0 t u E δ W)
    (sel : 8*u < 140 → PoolLower (sevenRow 13) 67 20 2 t u E δ W) :
    Cases W (t+E) E u δ := by
  obtain ⟨i,a,hi,row,ti,ri,pi,wi⟩ := all
  simp only [poolDrop,poolRate,poolWeight,if_true] at ti ri pi
  have li : i ≤ 7 := by omega
  have first : weight i 0 (t+E) t u E E δ ≤ W := by
    rwa [weight,lookup hi li row,paid_eq]
  have f := fun (j : Nat) => from_paths (j := j) he hu ut eu ed dt pop ht hi (by omega) (by omega) (by omega) first
  by_cases many : 18 ≤ u
  · exact f (j := 0) (by omega) (by omega) (by omega) (by omega) (Nat.zero_le _)
  obtain ⟨j,b,hj,row',tj,rj,pj,wj⟩ := sel (by omega)
  norm_num [poolDrop,poolRate,poolWeight] at tj rj pj
  have next : weight j 2 (t+E) t u E E δ ≤ W := by
    rwa [weight,lookup hj (by omega) row',paid_eq]
  exact f (j := j) (by omega) (by omega) (by omega) (by omega) next

end PoolScan

theorem pool_bound {W t E u δ : Nat} (he : 2 ≤ E) (hu : u ≤ E) (ut : u ≤ t) (eu : E ≤ 5*u)
    (ed : E ≤ δ) (dt : δ ≤ 5*t) (pop : t ≤ 46)
    (all : PoolLower (sevenRow 13) 67 20 0 t u E δ W)
    (sel : 8*u < 140 → PoolLower (sevenRow 13) 67 20 2 t u E δ W) :
    23479 ≤ 18*W+15*(t+E)+20*u+10*δ ∨
    10545 ≤ 8*W+4*(t+E)+10*E+12*u+3*δ ∨
    13639 ≤ 10*W+18*(t+E)+E+16*u+6*δ ∨
    14902 ≤ 10*W+12*(t+E)+16*E+85*u+11*δ ∨ 78 ≤ t+E := by
  by_cases done : 78 ≤ t+E
  · exact .inr (.inr (.inr (.inr done)))
  obtain a|b|c|d := PoolScan.reduce he hu ut eu ed dt pop (by omega) all sel
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl d)))

#print axioms pool_bound
end Erdos151.Order67.G11Core
