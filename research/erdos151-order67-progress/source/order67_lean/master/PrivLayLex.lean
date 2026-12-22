import order67_lean.master.PrivLayCheck

/-! Canonical relabelling. Minimize the row-major adjacency string.
Swapping two positions in the same class proves the lexicographic
comparison of their rows with the two mutual positions removed. -/
namespace Erdos151.Order67.Master.Priv.Lay

def Lex (f g : Nat → Bool) (n : Nat) : Prop :=
  ∀ k, k < n → f k ≠ g k → ∃ j, j ≤ k ∧ f j = false ∧ g j = true ∧
    ∀ i, i < j → f i = g i

theorem minimize {α : Type} (n : Nat) (P : α → Prop) (f : α → Nat → Bool)
    (nonempty : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → Lex (f x) (f y) n := by
  induction n generalizing P f with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,hx,fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    have boolTrue {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all
    have best : ∃ b : Bool, (∃ x, P x ∧ f x 0 = b) ∧
        ∀ y, P y → b ≠ f y 0 → b = false ∧ f y 0 = true := by
      by_cases h : ∃ x, P x ∧ f x 0 = false
      · refine ⟨false,h,?_⟩
        intro y _ ne
        exact ⟨rfl,boolTrue (Ne.symm ne)⟩
      obtain ⟨x,hx⟩ := nonempty
      have t (y) (hy : P y) : f y 0 = true :=
        boolTrue (fun e => h ⟨y,hy,e⟩)
      exact ⟨true,⟨x,hx,t _ hx⟩,fun y hy ne => (ne (t _ hy).symm).elim⟩
    obtain ⟨b,ok,small⟩ := best
    obtain ⟨x,⟨hx,ex⟩,lo⟩ := ih (fun x => P x ∧ f x 0 = b) (fun x i => f x (i+1)) ok
    refine ⟨x,hx,?_⟩
    intro y hy k hk ne
    by_cases e : b = f y 0
    · cases k with
      | zero => exact (ne (ex.trans e)).elim
      | succ k =>
        obtain ⟨j,le,u,v,eq⟩ := lo y ⟨hy,e.symm⟩ k (by omega) ne
        refine ⟨j+1,by omega,u,v,?_⟩
        rintro (_|i) hi
        · exact ex.trans e
        · exact eq i (by omega)
    obtain ⟨u,v⟩ := small y hy e
    exact ⟨0,Nat.zero_le _,ex.trans u,v,fun i l => (Nat.not_lt_zero i l).elim⟩

def swap (a b x : Nat) := if x = a then b else if x = b then a else x

theorem swap_left (a b : Nat) : swap a b a = b := by simp [swap]
theorem swap_right (a b : Nat) : swap a b b = a := by
  by_cases h : b = a <;> simp [swap,h]
theorem fixed {a b x} (na : x ≠ a) (nb : x ≠ b) : swap a b x = x := by
  simp [swap,na,nb]

def matrix (B : Nat → Nat → Bool) (z : Nat) := B (z / 17) (z % 17)
def move (B : Nat → Nat → Bool) (a b i j : Nat) := B (swap a b i) (swap a b j)

theorem atCell (B) (i j) (hj : j < 17) : matrix B (17 * i + j) = B i j := by
  unfold matrix
  rw [show (17*i+j)/17 = i by omega,show (17*i+j)%17 = j by omega]

theorem swapRows {B : Nat → Nat → Bool} {a b t}
    (symm : ∀ i j, B i j = B j i) (loop : ∀ i, B i i = false)
    (lex : Lex (matrix B) (matrix (move B a b)) 289)
    (ab : a < b) (hb : b < 17) (ht : t < 17) (na : t ≠ a) (nb : t ≠ b)
    (l : B a t = true) (r : B b t = false) :
    ∃ j, j < t ∧ j ≠ a ∧ j ≠ b ∧ B a j = false ∧ B b j = true := by
  have ha : a < 17 := by omega
  let k := min (17*a+t) (17*t+a)
  have lt : k < 289 := by unfold k; omega
  have diff : matrix B k = true ∧ matrix (move B a b) k = false := by
    unfold k
    by_cases e : 17*a+t ≤ 17*t+a
    · rw [Nat.min_eq_left e,atCell _ a t ht,atCell _ a t ht]
      exact ⟨l,by simp [move,swap_left,fixed na nb,r]⟩
    · rw [Nat.min_eq_right (by omega),atCell _ t a ha,atCell _ t a ha]
      exact ⟨(symm _ _).trans l,by simp [move,swap_left,fixed na nb,symm t b,r]⟩
  obtain ⟨m,le,m0,m1,before⟩ := lex k lt (by rw [diff.1,diff.2]; decide)
  have mk : m < k := by
    by_cases e : m = k
    · rw [e,diff.1] at m0
      contradiction
    omega
  let x := m / 17
  let y := m % 17
  have mx : 17*x+y = m := by unfold x y; omega
  have hx : x < 17 := by unfold x; omega
  have hy : y < 17 := by unfold y; omega
  have first (i j) (hj : j < 17) (ij : 17*i+j < m) :
      B i j = B (swap a b i) (swap a b j) := by
    have h := before _ ij
    rw [atCell _ i j hj,atCell _ i j hj] at h
    exact h
  change B x y = false at m0
  change B (swap a b x) (swap a b y) = true at m1
  have ne : x ≠ y := by
    intro e
    rw [e,loop] at m1
    contradiction
  unfold k at mk
  by_cases xa : x = a
  · have ya : y ≠ a := by omega
    by_cases yb : y = b
    · rw [xa,yb,swap_left,swap_right,symm b a,← xa,← yb,m0] at m1
      contradiction
    rw [xa,swap_left,fixed ya yb] at m1
    exact ⟨y,by omega,ya,yb,by rwa [← xa],m1⟩
  by_cases xb : x = b
  · have yb : y ≠ b := by omega
    by_cases ya : y = a
    · rw [xb,ya,swap_right,swap_left,symm a b,← xb,← ya,m0] at m1
      contradiction
    have h := first a y hy (by omega)
    rw [xb,swap_right,fixed ya yb] at m1
    rw [swap_left,fixed ya yb,← xb,m0] at h
    rw [h] at m1
    contradiction
  rw [fixed xa xb] at m1
  by_cases ya : y = a
  · rw [ya,swap_left,symm x b] at m1
    exact ⟨x,by omega,xa,xb,by rw [symm a x,← ya,m0],m1⟩
  by_cases yb : y = b
  · have h := first x a ha (by omega)
    rw [yb,swap_right] at m1
    rw [fixed xa xb,swap_left,← yb,m0] at h
    rw [h] at m1
    contradiction
  rw [fixed ya yb,m0] at m1
  contradiction

end Erdos151.Order67.Master.Priv.Lay
