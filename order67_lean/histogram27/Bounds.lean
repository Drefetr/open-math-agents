import order67_lean.histogram27.Check
import order67_lean.histogram27.Ramsey
import order67_lean.histogram27.Starts

/-! Ramsey prefix rejection and compression of the outer census.
The proof needs no assertion that a surviving histogram is realizable. -/
namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

variable {s w : Nat} {p : Row}

theorem terminal (h : Real s w p) : Floors s w := by
  obtain ⟨F,P,k,v,_⟩ := h
  have z := v.good (fun _ => False) (fun _ a => a.elim) (fun _ _ a => a.elim)
  have n : count (fun _ : V => False) = 0 := count_empty (fun _ a => a)
  simpa [n,cost,keep] using z

/-- The independent extension can be sought inside any prefix. In the
certificate the population has already been restricted to this prefix. -/
theorem rejectPrefix (j : Nat)
    (bad : 1 ≤ j ∧ j ≤ 6 ∧ ramsey j ≤ p.size ∧
      ((s+j = 5 ∧ w+p.cost < 8+p.cheap (p.size-j)) ∨
       (s+j = 6 ∧ w+p.cost < 13+p.cheap (p.size-j)))) : ¬ Real s w p := by
  rintro ⟨F,P,k,v,rfl⟩
  rw [size_eq v.small] at bad
  obtain ⟨A,sub,n,ind⟩ := independent_of_size v.tf P j bad.1 bad.2.1 bad.2.2.1
  have a := v.good _ sub ind
  have b := expensive v.small sub
  rw [n] at a b
  unfold Floors at a
  omega

def survivor : Row := ⟨0,2,15,23⟩
def singletonRow : Row := ⟨0,1,4,0⟩

def column (l : List (Ban 0 0)) (a b c : Nat) : Bool :=
  let d := 59 - (4*a+3*b+2*c)
  let p : Row := ⟨a,b,c,d⟩
  40 < p.size || p == survivor || blocked l p

def cover (l : List (Ban 0 0)) : Bool :=
  uptoN (fun a => uptoN (fun b => uptoN (column l a b) (17-a-b)) (13-a)) 13

/-- For each triple use the weakest (smallest) admissible fourth
coordinate. At the exceptional triple there is no room to increase it. -/
theorem cover_ok (l : List (Ban 0 0)) (h : cover l = true) (start : Start p)
    (g : blocked l p = false) : p = survivor := by
  rcases p with ⟨a,b,c,d⟩
  simp only [Start,Row.size] at start
  have x := uptoN_ok (i := a) h (by omega)
  have y := uptoN_ok (i := b) x (by omega)
  have z := uptoN_ok (i := c) y (by omega)
  simp only [column,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at z
  rcases z with (big|eq)|no
  · simp only [Row.size] at big
    omega
  · simp only [survivor,Row.mk.injEq] at eq ⊢
    omega
  · obtain ⟨x,hx,e⟩ := List.any_eq_true.mp no
    have contra : blocked l ⟨a,b,c,d⟩ = true := by
      unfold blocked
      rw [List.any_eq_true]
      refine ⟨x,hx,?_⟩
      simp only [dominated,Bool.and_eq_true,decide_eq_true_eq,Row.size] at e ⊢
      refine ⟨e.1,decide_eq_true ?_⟩
      have z := of_decide_eq_true e.2
      omega
    rw [contra] at g
    cases g

def Admissible (l : List (Ban 1 1)) (r : Row) : Prop :=
  r.fits (survivor.drop 1) ∧ Allowed 0 0 r ∧ blocked l ((survivor.drop 1).sub r) = false

theorem singleton_ok (l : List (Ban 1 1))
    (h : checkRow 0 0 survivor 1 (fun r => r == singletonRow) l = true)
    {r : Row} (v : Admissible l r) : r = singletonRow := by
  obtain ⟨fit,a,no⟩ := v
  simp only [checkRow,show (survivor.get 1 == 0) = false from rfl,Bool.false_or] at h
  have b := a.1
  have t := box_ok h fit (by omega)
  simpa only [passes_ok a,Bool.not_true,Bool.or_false,no,beq_iff_eq] using t

theorem unblocked {l : List (Ban s w)} (g : Real s w p) : blocked l p = false := by
  cases h : blocked l p
  · rfl
  · exact (blocked_ok h g).elim

end Erdos151.Order67.Weighted27
