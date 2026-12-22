import order67_lean.master.FloorPentagon

/-! Each surviving sparse search has an explicit minimum degree and
a small set of permitted component orders. -/
namespace Erdos151.Order67.Master.Sparse
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

/-- Floor of the minimum degree. The higher rows use the two-end
budget test or the closed-neighbourhood bound in isolation. -/
def minimum (n m : Nat) : Nat :=
  match n,m with
  | 30,63 | 32,77 | 33,85 | 38,109 | 39,117 => 3
  | 37,99 | 37,100 | 38,108 => 4
  | 38,107 => 5
  | _,_ => 2

def rates (n m : Nat) : Int × Int × Int × Int :=
  match n,m with
  | 30,63 => (3,-13,3,11)
  | 32,77 => (3,-15,4,15)
  | 33,85 => (5,-27,5,23)
  | 37,99 => (5,-27,1,5)
  | 37,100 => (5,-28,5,23)
  | 38,107 => (4,-23,4,20)
  | 38,108 => (4,-24,5,25)
  | 39,117 => (6,-38,6,35)
  | _,_ => (0,0,0,0)

def advance (s n m b d : Nat) (r : List Nat) : Bool :=
  let (a,c,w,v) := rates n m
  decide (m < val r (n-1-d) + d*d ∨
    (d = 2 ∧ m < val r (n-1-d) + 5)) || costTest s n m b d r a c w v

def guardCost (s n m b : Nat) (r : List Nat) : Bool :=
  (List.range (minimum n m)).all fun d => decide (d < 2) || advance s n m b d r

variable {F : Host} {P : Set67} {s n m b d u : Nat} {r t : List Nat}

theorem advance_ok (h : FloorWindow F P s n m b r t) (lo : ∀ i, P i → d ≤ into F P i)
    (ok : advance s n m b d r = true) :
    ∀ i, P i → d+1 ≤ into F P i := by
  rcases Bool.or_eq_true_iff.mp ok with small|pass
  · intro i hi
    apply Nat.le_of_not_gt
    intro bad
    have e : into F P i = d := by have := lo i hi; omega
    have val' : (d : Int)*d ≤ mass F (link F P i) P := by
      rw [show (d : Int)*d = (count (link F P i) : Int)*d by
        rw [show count (link F P i) = d from e],←total_keep]
      apply total_le
      intro x
      by_cases p : link F P i x
      · have := lo x p.1
        simp only [keep,if_pos p]
        omega
      simp [keep,p]
    have em := h.localBound i hi
    rw [e] at em
    have := of_decide_eq_true small
    have := h.two i hi
    rw [←Int.natCast_mul] at val'
    omega
  exact paired_step h lo pass

theorem min_ok (h : FloorWindow F P s n m b r t) (ok : guardCost s n m b r = true) :
    ∀ i, P i → minimum n m ≤ into F P i := by
  suffices ∀ d, d ≤ minimum n m → ∀ i, P i → d ≤ into F P i from
    this _ (Nat.le_refl _)
  intro d
  induction d with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ d ih =>
    intro le
    by_cases l : d < 2
    · intro i hi
      have := (h.degrees i hi).1
      omega
    have z := List.all_eq_true.mp ok d (List.mem_range.mpr le)
    exact advance_ok h (ih (by omega)) ((Bool.or_eq_true_iff.mp z).resolve_left
      (fun t => l (of_decide_eq_true t)))

structure Candidate (F : Host) (P : Set67) (s n m b : Nat) (r t : List Nat) : Prop
    extends FloorWindow F P s n m b r t where
  lower : ∀ i, P i → minimum n m ≤ into F P i
  split : Separation F P
  block : NoArticulation F P
  fold : FoldTest F P r
  pentagon : Pentagons F P

def ExcludeCandidates (k n lo hi b : Nat) (r t : List Nat) : Prop :=
  ∀ (F : Host) (P : Set67) (m : Nat), lo ≤ m → m ≤ hi →
    Candidate F P k n m b r t → False

def gate (s n l u b : Nat) (r : List Nat) : Bool :=
  decide (s ≤ 9 ∧ u < val r (n-2) + 2) && checkSplit s n u r &&
    (List.range (u+1-l)).all fun i => guardCost (s+1) n (l+i) b r

theorem gate_closed {l : Nat} (pass : gate s n l u b r = true) (ok : Valid s r)
    (no : ExcludeCandidates (s+1) n l u b r t) (h : FloorWindow F P (s+1) n m b r t)
    (lo : l ≤ m) (hi : m ≤ u) : False := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨top,strict⟩,chk⟩,cost⟩ := pass
  have v := List.all_eq_true.mp cost (m-l) (List.mem_range.mpr (by omega))
  rw [show l+(m-l) = m by omega] at v
  have fold := fold_test h.toFloorCore ok
  exact no F P m lo hi ⟨h,min_ok h v,
    separation ok top chk h.triangleFree h.bound h.order (by rw [h.size]; omega),
    no_cut_vertex h.toFloorCore,fold,force_pentagon h fold (by omega)⟩

end Erdos151.Order67.Master.Sparse
