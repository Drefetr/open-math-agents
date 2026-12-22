import order67_lean.lower33.Lower33
import order67_lean.histogram27.Ramsey

/-! Triangle-free floors on subsets of the original labels. An entry is in
undirected edges. Its conclusion counts both orientations, even on isolates. -/
namespace Erdos151.Order67.ComparisonFloors
open Reduction Exterior41 Weighted27.Ramsey

abbrev TF (F : Host) := ∀ i j k, ¬ Tri F i j k

def Floor (s n b : Nat) : Prop :=
  ∀ F : Host, TF F → ∀ P : Set67, Bound F P s → count P = n → 2 * (b : Int) ≤ mass F P P

theorem restricted {s n b : Nat} (fl : Floor s n b) {F : Host} {P : Set67}
    (tf : ∀ i, P i → ∀ j, P j → ∀ k, P k → ¬ Tri F i j k)
    (cap : Bound F P s) (size : count P = n) : 2 * (b : Int) ≤ twice (cut F P) := by
  have tf' : TF (cut F P) := fun i j k h =>
    tf i h.1.2.1 j h.2.1.2.1 k h.2.2.2.1 ⟨h.1.1,h.2.1.1,h.2.2.1⟩
  have cap' : Bound (cut F P) P s := by
    intro S sub ind
    exact cap S sub (fun i j a b e => ind i j a b ⟨e,sub _ a,sub _ b⟩)
  have eq : cut (cut F P) P = cut F P :=
    Graph.ext (fun _ _ e => e.1) (fun _ _ e => ⟨e,e.2⟩)
  have h := fl _ tf' _ cap' size
  rw [mass_edges,eq,← twice_edges] at h
  exact h

theorem zero (s n : Nat) : Floor s n 0 := by
  intro F _ P _ _
  change 0 ≤ mass F P P
  apply total_nonneg
  intro i
  unfold keep
  split <;> omega

theorem weaken {s n u v : Nat} (h : Floor s n u) (le : v ≤ u) : Floor s n v := by
  intro F t P b e
  have := h F t P b e
  omega

def Limit (s top : Nat) := ∀ F : Host, TF F → Upper F s top

theorem ambient (s : Nat) : Limit s 67 := by
  intro _ _ P _
  exact Nat.le_trans (count_mono (T := fun _ => True) (S := P) (fun _ _ => trivial))
    (Nat.le_of_eq (count_all 67))

theorem bound_mass {F : Host} {s : Nat} {P : Set67} (tf : TF F) (b : Bound F P s) :
    mass F P P ≤ (count P : Int) * s := by
  rw [← total_keep]
  apply total_le
  intro x
  have := deg_upper tf b x
  by_cases p : P x <;> simp [keep,p]
  exact this

theorem limit_of_floor {s n v : Nat} (h : Floor s (n+1) v)
    (lt : (n+1)*s < 2*v) : Limit s n := by
  intro F tf P b
  apply Classical.byContradiction
  intro no
  obtain ⟨S,sub,sz⟩ := select (P := P) (k := n+1) (by omega)
  have b' : Bound F S s := fun A a => b A (fun x p => sub x (a x p))
  have lo := h F tf S b' sz
  have hi := bound_mass tf b'
  rw [sz,← Int.natCast_mul] at hi
  omega

def val (r : List Nat) (n : Nat) := r.getD n 0

def Valid (s : Nat) (r : List Nat) := ∀ n, Floor s n (val r n)

/-- All admissible degrees must be included. The strict test at b−1
incorporates the final rounding, using parity of the directed count. -/
def test (s top : Nat) (prev : List Nat) (n b a c : Nat) : Bool :=
  decide (2*a < n ∧ (n - 2*a) * (b-1) < n*c) &&
  (List.range (s+2)).all fun d =>
    decide (n ≤ d ∨ top < n-1-d ∨ c+a*d ≤ d*d + val prev (n-1-d))

private theorem roundUp {n a b c : Nat} {m : Int}
    (pos : 2*a < n) (strict : (n-2*a)*(b-1) < n*c)
    (le : 2 * (a : Int) * (2*m) ≤ (2*m - 2 * (c : Int)) * (n : Int)) :
    2 * (b : Int) ≤ 2*m := by
  have h := Int.ofNat_lt.mpr strict
  rw [Int.natCast_mul,Int.natCast_mul,Int.ofNat_sub (Nat.le_of_lt pos),
    Int.natCast_mul] at h
  have small : (b : Int) - 1 ≤ ((b - 1 : Nat) : Int) := by omega
  have p : 0 < (n : Int) - 2*a := by omega
  have lower := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt p)
  rw [Int.mul_comm _ (n : Int), Int.mul_sub,Int.mul_left_comm (n : Int),
      Int.mul_left_comm (n : Int),Int.mul_assoc,Int.mul_left_comm (a : Int)] at le
  have key : (n : Int)*c ≤ ((n : Int)-2*a)*m := by
    rw [Int.sub_mul,Int.mul_assoc]
    omega
  have lt := Int.lt_of_mul_lt_mul_left
    (Int.lt_of_le_of_lt lower (Int.lt_of_lt_of_le h key)) (Int.le_of_lt p)
  omega

theorem step {s top n b a c : Nat} {prev : List Nat}
    (lim : Limit s top) (old : Valid s prev) (pass : test s top prev n b a c = true) :
    Floor (s+1) n b := by
  intro F tf P cap size
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at pass
  have h := (deficiency tf P (2 * (c : Int)) (2 * (a : Int)) (by
    intro x hx
    have sz := split_size hx F
    have d := deg_upper tf cap x
    have sm := shrink cap hx
    have up := lim F tf _ sm
    have eq : count (far F P x) = n - 1 - into F P x := by omega
    have child := old _ F tf _ sm eq
    have point := pass.2 (into F P x) (by omega)
    have point' : c + a * into F P x ≤ into F P x * into F P x +
        val prev (n - 1 - into F P x) := by omega
    have z := Int.ofNat_le.mpr point'
    simp only [Int.natCast_add,Int.natCast_mul] at z
    rw [Int.mul_assoc]
    omega)).1
  rw [size,mass_edges] at h
  rw [mass_edges]
  exact roundUp pass.1.1 pass.1.2 h

def Seeds (s : Nat) (items : List (Nat × Nat)) :=
  ∀ p ∈ items, Floor s p.1 p.2

def check (s top : Nat) (prev : List Nat) (items : List (Nat × Nat))
    (row : List Nat) (lines : List (Nat × Nat)) : Bool :=
  (List.range row.length).all fun n =>
    let b := val row n
    let ac := lines.getD n (0,0)
    b == 0 || items.contains (n,b) || test s top prev n b ac.1 ac.2

theorem iterate {s top : Nat} {prev row : List Nat} {items lines : List (Nat × Nat)}
    (lim : Limit s top) (old : Valid s prev) (given : Seeds (s+1) items)
    (ok : check s top prev items row lines = true) : Valid (s+1) row := by
  intro n
  by_cases h : n < row.length
  · have p := List.all_eq_true.mp ok n (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at p
    rcases p with ((z|a)|p)
    · rw [z]; exact zero _ _
    · exact given (n,val row n) a
    · exact step lim old p
  · have e : val row n = 0 := by simp [val,List.getD,List.getElem?_eq_none (by omega : row.length ≤ n)]
    rw [e]
    exact zero _ _

theorem empty : Valid 0 [] := fun n => by
  simp [val,List.getD]
  exact zero _ _

end Erdos151.Order67.ComparisonFloors
