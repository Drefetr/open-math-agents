import order67_lean.floor125.Floor125

/-! Functional graphs of star successors.  A first return is parametrized
by its number of steps minus one so it always has positive length. -/

namespace Erdos151.Order67.Master.Orbit
open Reduction Exterior41

def walk (f : V → V) (x : V) : Nat → V
  | 0 => x
  | i+1 => f (walk f x i)

variable {f g : V → V} {x y z w : V} {i j k n : Nat} {P : Set67}

@[simp] theorem zero : walk f x 0 = x := rfl
@[simp] theorem step : walk f x (i+1) = f (walk f x i) := rfl

theorem plus (f : V → V) (x : V) (i j : Nat) :
    walk f x (i+j) = walk f (walk f x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, step, ih, step]

theorem tail (f : V → V) (x : V) (i : Nat) :
    walk f (f x) i = walk f x (i+1) := by
  rw [Nat.add_comm, plus]
  rfl

def Reaches (f : V → V) (x y : V) : Prop := ∃ n, walk f x n = y

def Loops (f : V → V) (x : V) : Prop := Reaches f (f x) x

theorem here : Reaches f x x := ⟨0,rfl⟩
theorem next : Reaches f x (f x) := ⟨1,rfl⟩

theorem Reaches.thenGo (a : Reaches f x y) (b : Reaches f y z) : Reaches f x z := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨_,plus f x i j⟩

theorem Reaches.total (a : Reaches f x y) (b : Reaches f x z) :
    Reaches f y z ∨ Reaches f z y := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  rcases Nat.le_total i j with h|h
  · exact .inl ⟨j-i,by rw [← plus, Nat.add_sub_of_le h]⟩
  · exact .inr ⟨i-j,by rw [← plus, Nat.add_sub_of_le h]⟩

theorem Reaches.keeps (a : Reaches f x y) (px : P x) (h : ∀ i, P i → P (f i)) : P y := by
  obtain ⟨n,rfl⟩ := a
  induction n with
  | zero => exact px
  | succ n ih => exact h _ ih

theorem Loops.back (a : Loops f x) (b : Reaches f x y) : Reaches f y x := by
  obtain ⟨n,rfl⟩ := b
  induction n with
  | zero => exact here
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    exact Reaches.thenGo ⟨k,by rw [step,tail,step,hk]⟩ a

theorem Loops.down (a : Loops f x) (b : Reaches f x y) : Loops f y := by
  obtain ⟨n,rfl⟩ := b
  induction n with
  | zero => exact a
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k,by rw [step,tail,step,hk]⟩

theorem ofPair (a : Reaches f x y) (b : Reaches f y x) (ne : x ≠ y) : Loops f x := by
  obtain ⟨i,rfl⟩ := a
  cases i with
  | zero => contradiction
  | succ i => exact Reaches.thenGo ⟨i,tail f x i⟩ b

theorem eventual (f : V → V) (x : V) : ∃ y, Reaches f x y ∧ Loops f y := by
  apply Classical.byContradiction
  intro bad
  have inj (i j : Fin 68) (eq : walk f x i = walk f x j) : i = j := by
    have ex (a b : Nat) (lt : a < b) (eq : walk f x a = walk f x b) : False := by
      refine bad ⟨_,⟨a,rfl⟩,b-a-1,?_⟩
      rw [tail,← plus,show a + (b-a-1+1) = b by omega,eq]
    exact Fin.ext (Nat.le_antisymm
      (Nat.le_of_not_gt fun h => ex _ _ h eq.symm) (Nat.le_of_not_gt fun h => ex _ _ h eq))
  have nd : ((List.finRange 68).map fun i : Fin 68 => walk f x i).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne h => ne (inj _ _ h)) (List.nodup_finRange _)
  have sub : ((List.finRange 68).map fun i : Fin 68 => walk f x i) ⊆ List.finRange 67 :=
    fun _ _ => List.mem_finRange _
  have := nd.length_le_of_subset sub
  rw [List.length_map,List.length_finRange,List.length_finRange] at this
  omega

structure First (f : V → V) (x : V) (n : Nat) : Prop where
  returns : walk f x (n+1) = x
  least : ∀ i, i < n → walk f x (i+1) ≠ x

theorem Loops.first (a : Loops f x) : ∃ n, First f x n := by
  obtain ⟨n,h⟩ := a
  rw [tail] at h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : ∃ i, i < n ∧ walk f x (i+1) = x
    · obtain ⟨i,lt,hi⟩ := early
      exact ih i lt hi
    exact ⟨n,h,fun i lt eq => early ⟨i,lt,eq⟩⟩

theorem First.loop (a : First f x n) : Loops f x := ⟨n,by rw [tail,a.returns]⟩

theorem First.unique (a : First f x n) (b : First f x i) : i = n :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => b.least _ h a.returns)
    (Nat.le_of_not_gt fun h => a.least _ h b.returns)

theorem First.inj (a : First f x n) (hi : i ≤ n) (hj : j ≤ n)
    (eq : walk f x i = walk f x j) : i = j := by
  have aux {p q : Nat} (lt : p < q) (le : q ≤ n) (he : walk f x p = walk f x q) : False := by
    apply a.least (p+(n-q)) (by omega)
    rw [Nat.add_assoc,plus,he,← plus,show q+(n-q+1) = n+1 by omega,a.returns]
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => aux h hi eq.symm)
    (Nat.le_of_not_gt fun h => aux h hj eq)

theorem First.index (a : First f x n) (b : Reaches f x y) : ∃ i, i ≤ n ∧ walk f x i = y := by
  obtain ⟨j,rfl⟩ := b
  induction j with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ j ih =>
    obtain ⟨i,le,h⟩ := ih
    by_cases e : i = n
    · exact ⟨0,Nat.zero_le _,by rw [step,← h,e];exact a.returns.symm⟩
    exact ⟨i+1,by omega,by rw [step,h,step]⟩

theorem First.last (a : First f x n) (b : Reaches f x y) (h : f y = x) :
    y = walk f x n := by
  obtain ⟨i,le,rfl⟩ := a.index b
  have ie : i = n := Nat.le_antisymm le (Nat.le_of_not_gt fun e => a.least i e h)
  rw [ie]

/-- The first return can be recovered from any vertex common to two
cycles except at the modified position. -/
def Update (f g : V → V) (x : V) : Prop := ∀ y, y ≠ x → g y = f y

theorem Update.symm (u : Update f g x) : Update g f x := fun _ h => (u _ h).symm

theorem Reaches.transfer (h : Reaches f y z) (u : Update f g x) (avoid : ¬ Reaches f y x) :
    Reaches g y z := by
  obtain ⟨i,rfl⟩ := h
  induction i with
  | zero => exact here
  | succ i ih =>
    rw [step,← u _ (fun e => avoid ⟨i,e⟩)]
    exact ih.thenGo next

theorem Loops.transfer (h : Loops f y) (u : Update f g x) (avoid : ¬ Reaches f y x) :
    Loops g y := by
  unfold Loops
  rw [u y (fun e => avoid ⟨0,e⟩)]
  exact Reaches.transfer h u (fun a => avoid (next.thenGo a))

theorem First.overlap (a : First f x n) (b : First g x i) (u : Update f g x)
    (ny : y ≠ x) (fy : Reaches f x y) (gy : Reaches g x y) :
    walk f x n = walk g x i := by
  obtain ⟨j,le,rfl⟩ := a.index fy
  have aux (m : Nat) (lo : j ≤ m) (hi : m ≤ n) : Reaches g x (walk f x m) := by
    induction m with
    | zero => have := Nat.eq_zero_of_le_zero lo;subst j; exact gy
    | succ m ih =>
      by_cases eq : j = m + 1
      · subst j;exact gy
      have ne : walk f x m ≠ x := by
        cases m with
        | zero =>
          have : j = 0 := by omega
          subst j
          contradiction
        | succ m => exact a.least _ (by omega)
      rw [step,← u _ ne]
      exact (ih (by omega) (by omega)).thenGo next
  apply b.last (aux n le (Nat.le_refl _))
  have neq : walk f x n ≠ x := by
    cases n with
    | zero => have := Nat.eq_zero_of_le_zero le;subst j; contradiction
    | succ n => exact a.least _ (by omega)
  rw [u _ neq]
  exact a.returns

end Erdos151.Order67.Master.Orbit
