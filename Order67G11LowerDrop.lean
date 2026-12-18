import Order67G11LowerNine

/-!
Numerical parts of the strict drop for live sets of size at most 38.
The first result uses the seven critical eight-link codes of LowerNine.
The degree sum estimate uses one fixed multiplier for triangle incidences.
The last theorem takes the crossing estimates and the exceptional case
exclusion of Order67StrictCut.md as hypotheses.
-/
namespace Erdos151.Order67.G11.LowerDrop
open LowerNine

def deg (g i : Nat) := (old.filter fun j => g.testBit (9*i+j)).length
def sel (a : Nat) := old.filter (a.testBit ·)
def cnt (g a : Nat) :=
  ((edges g).filter fun (i,j) => a.testBit i && a.testBit j).length

def checkLink (g a : Nat) : Bool :=
  let T := sel a
  let ok := T.all fun i =>
    deg g i ≤ 3 && (T.filter fun j => g.testBit (9*i+j)).length ≤ 1
  !ok || (T.length ≤ 6 && cnt g a ≤ 2 && T.length ≤ 4 + cnt g a &&
    (T.length != 6 || old.all fun i => a.testBit i || deg g i == 4))

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem link_rows : ∀ a : Fin 256, (codes.all fun g => checkLink g a.val) = true := by
  decide +kernel

theorem check_selected {g : Nat} (h : g ∈ codes) (a : Fin 256) :
    checkLink g a.val = true :=
  List.all_eq_true.mp (link_rows a) g h

/-- A selected subset of light neighbours in a critical eight-link. -/
theorem selected_bounds {g : Nat} (hg : g ∈ codes) (a : Fin 256)
    (ok : ∀ i ∈ sel a.val, deg g i ≤ 3 ∧
        ((sel a.val).filter fun j => g.testBit (9*i+j)).length ≤ 1) :
    (sel a.val).length ≤ 6 ∧ cnt g a.val ≤ 2 ∧
    (sel a.val).length ≤ 4 + cnt g a.val ∧
    ((sel a.val).length = 6 → ∀ i ∈ old, i ∉ sel a.val → deg g i = 4) := by
  have h := check_selected hg a
  let F (i : Nat) := decide (deg g i ≤ 3) &&
    decide (((sel a.val).filter fun j => g.testBit (9*i+j)).length ≤ 1)
  have f : (sel a.val).all F = true := by
    apply List.all_eq_true.mpr
    intro i hi
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ok i hi).1,decide_eq_true (ok i hi).2⟩
  simp only [checkLink] at h
  unfold F at f
  simp only [f,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩
  intro eq i hi out
  have p := List.all_eq_true.mp (h.2.resolve_left (fun hn => hn eq)) i hi
  have na : ¬a.val.testBit i = true := fun ha => out (List.mem_filter.mpr ⟨hi,ha⟩)
  exact eq_of_beq ((Bool.or_eq_true_iff.mp p).resolve_left na)

/-- A sixfold degree charge. The term 3*d*u sums to at most (r+3)
times the sum of u, by the degree sum bound on every light triangle. -/
theorem charge (r d u : Nat) (hr : 9 ≤ r) (hd : d ≤ 6) (hu : u ≤ 2) (hm : d ≤ 4+u) :
    6*d + (r+3)*u ≤ max (r+18) (2*r+6) + 3*d*u := by
  have cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

abbrev Pair := Nat × Nat
def light (p : Pair) : Prop := p.1 ≤ 6 ∧ p.2 ≤ 2 ∧ p.1 ≤ 4+p.2

private theorem linear (r : Nat) (hr : 9 ≤ r) (l : List Pair) (h : ∀ p ∈ l, light p) :
    6*(l.map Prod.fst).sum + (r+3)*(l.map Prod.snd).sum ≤
      l.length * max (r+18) (2*r+6) + (l.map fun p => 3*p.1*p.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hd,hu,hm⟩ := h p (by simp)
    have step := charge r p.1 p.2 hr hd hu hm
    have rest := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at step rest ⊢
    omega

theorem light_degree_sum (l : List Pair) (hr : 9 ≤ l.length) (h : ∀ p ∈ l, light p)
    (tri : (l.map fun p => 3*p.1*p.2).sum ≤ (l.length+3)*(l.map Prod.snd).sum) :
    6*(l.map Prod.fst).sum ≤ l.length * max (l.length+18) (2*l.length+6) := by
  have := linear l.length hr l h
  omega

/-- The surviving set has at least 21 vertices. Thus c ≤ 17. -/
theorem small_drop {c s D : Nat} (hc : 2 ≤ c) (top : c ≤ 10)
    (turan : 8*c + 2*s ≤ D + 2*(c*c/3))
    (allLight : s = 0 → 2*c ≤ D) :
    (c = 2 → 14+2*s ≤ D) ∧ (3 ≤ c → 16 ≤ D) := by
  have cases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
      c = 8 ∨ c = 9 ∨ c = 10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem large_scan : ∀ a : Fin 3, ∀ r : Fin 18,
    (11 ≤ a.val+r.val ∧ a.val+r.val ≤ 17 ∧
     6*(8*r.val) ≤ r.val * max (r.val+18) (2*r.val+6) + 6*(14+8*a.val) ∧
     8*r.val ≤ 6*r.val+14+8*a.val) →
    (a.val = 2 ∧ r.val = 15) := by
  decide +kernel

/-- L is the degree sum inside the lost light set. p is the cut size,
s the lost excess and a the number of positive-excess lost vertices. -/
theorem large_drop {a r s p L : Nat} (lo : 11 ≤ a+r) (hi : a+r ≤ 17)
    (positives : a ≤ s) (cut : 11 ≤ p) (strict : s ≤ 3 → 12 ≤ p)
    (incidence : 8*r ≤ L + 8*a + s + p)
    (cap : L ≤ 6*r) (tri : 6*L ≤ r * max (r+18) (2*r+6))
    (even : (s+p)%2 = 0)
    (exception : a = 2 → r = 15 → s = 2 → p = 12 → L = 90 → False) :
    16 ≤ s+p := by
  by_cases small : s+p ≤ 14
  · have hh := strict (by omega)
    have h := large_scan ⟨a,by omega⟩ ⟨r,by omega⟩
    have eq : a = 2 ∧ r = 15 := h ⟨lo,hi,by dsimp; omega,by dsimp; omega⟩
    exact (exception eq.1 eq.2 (by omega) (by omega) (by omega)).elim
  omega

#print axioms selected_bounds
#print axioms light_degree_sum
#print axioms small_drop
#print axioms large_drop
end Erdos151.Order67.G11.LowerDrop
