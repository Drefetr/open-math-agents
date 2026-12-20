import order67_lean.private41.Family

/-! Reduction to the exceptional subfamilies of the private-group calculation.
A shape at level k with parameters (b,n) asks for b groups of size k+1
and n−b of size k. The enumeration in this file checks coverage by shapes,
leaving their graph exclusions explicit. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {F : Host} {A W : Set67} {D : V → Set67}

/-- I is the set of larger groups, J the entire selected subfamily. -/
def ExactShape (A : Set67) (D : V → Set67) (k b n : Nat) : Prop :=
  ∃ I J : Set67, (∀ x, I x → J x) ∧ (∀ x, J x → A x) ∧
    count I = b ∧ count J = n ∧
    (∀ x, I x → count (D x) = k+1) ∧
    (∀ x, J x → ¬ I x → count (D x) = k) ∧
    (∀ x, ¬ J x → count (D x) = 0)

/-- Dropping positions preserves all tests, including simultaneous independence. -/
theorem Family.trim (f : Family F A W D) {D' : V → Set67}
    (sub : ∀ x y, D' x y → D x y) : Family F A W D' := by
  refine ⟨f.tf,fun x y a h => f.dis x y a (sub x y h),
    fun x t y a b h u => f.unique x t y a b (sub x y h) (sub t y u),
    fun x a y z h u => f.ind x a y z (sub x y h) (sub x z u),
    fun x a => Nat.le_trans (count_mono (sub x)) (f.small x a),?_⟩
  intro I ia S inc ind
  apply f.bound I ia S _ ind
  intro y hy
  rcases inc y hy with h|⟨x,i,p⟩
  · exact .inl h
  · exact .inr ⟨x,i,sub x y p⟩

def tier (A : Set67) (D : V → Set67) (k : Nat) : Set67 :=
  fun x => A x ∧ k ≤ count (D x)

/-- Count thresholds suffice to select actual distinct anchors. Truncate
their groups within the given F and W, leaving all unused groups empty. -/
theorem extractShape (f : Family F A W D) {k b n : Nat}
    (bn : b ≤ n) (big : b ≤ count (tier A D (k+1))) (all : n ≤ count (tier A D k)) :
    ∃ D' : V → Set67, (∀ x y, D' x y → D x y) ∧ Family F A W D' ∧
      ExactShape A D' k b n := by
  classical
  obtain ⟨I,large,bi⟩ := select big
  let L := fun x => tier A D k x ∧ ¬ I x
  have enough : n-b ≤ count L := by
    have cover := count_cover_le (U := tier A D k) (S := I) (T := L)
      (fun x hx => (Classical.em (I x)).imp_right fun no => ⟨hx,no⟩)
    omega
  obtain ⟨T,rest,nt⟩ := select enough
  let J := fun x => I x ∨ T x
  have ja (x) (hx : J x) : A x := hx.elim (fun h => (large x h).1) (fun h => (rest x h).1.1)
  have nj : count J = n := by
    have low := count_disjoint_le (U := J) (S := I) (T := T)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun x i h => (rest x h).2 i)
    have high := count_cover_le (U := J) (S := I) (T := T) (fun _ h => h)
    omega
  let target := fun x => if I x then k+1 else if J x then k else 0
  have le (x) : target x ≤ count (D x) := by
    unfold target
    split
    · exact (large x ‹I x›).2
    split
    · exact (rest x ((show I x ∨ T x from ‹J x›).resolve_left ‹¬ I x›)).1.2
    · exact Nat.zero_le _
  let D' := fun x => Classical.choose (select (le x))
  have spec (x) : (∀ y, D' x y → D x y) ∧ count (D' x) = target x :=
    Classical.choose_spec (select (le x))
  have sub (x) := (spec x).1
  refine ⟨D',sub,f.trim sub,I,J,(fun _ h => .inl h),ja,bi,nj,?_,?_,?_⟩
  · intro x h
    simp [(spec x).2,target,h]
  · intro x j i
    simp [(spec x).2,target,j,i]
  · intro x j
    have i : ¬ I x := fun h => j (.inl h)
    simp [(spec x).2,target,j,i]

def Excludes (a z k : Nat) (tests : List (Nat × Nat)) : Prop :=
  ∀ {F : Host} {A W : Set67} {D : V → Set67}, Family F A W D →
    count A = a → count W = z → ∀ b n, (b,n) ∈ tests → ¬ ExactShape A D k b n

/-- Each pair represents (number of larger groups, total number of groups).
The second and third patterns at (10,7), and the patterns at (10,6) and
(10,5), concern one common completion of all the indicated groups. -/
structure ShapeTests : Prop where
  nine11 : Excludes 9 11 4 [(2,2),(1,3),(0,4)]
  ten8 : Excludes 10 8 3 [(2,2),(1,2),(0,5)]
  ten7 : Excludes 10 7 3 [(3,3),(2,6),(1,10)]
  ten6 : Excludes 10 6 3 [(4,4)]
  ten5 : Excludes 10 5 3 [(6,6)]

/-- Enumerate just 0 ≤ b ≤ n ≤ 10. Skip a row only when it contains a
forbidden shape. The weight on n can be zero for a count of fours alone. -/
def shapeCheck (tests : List (Nat × Nat)) (w c : Nat) : Bool :=
  (List.range 11).all fun n => (List.range (n+1)).all fun b =>
    tests.any (fun p => decide (p.1 ≤ p.2 ∧ p.1 ≤ b ∧ p.2 ≤ n)) ||
      decide (b + w*n ≤ c)

theorem shapeLimit (f : Family F A W D) {a z k w c : Nat} {tests : List (Nat × Nat)}
    (size : count A = a) (small : a ≤ 10) (orderW : count W = z)
    (no : Excludes a z k tests) (check : shapeCheck tests w c = true) :
    count (tier A D (k+1)) + w * count (tier A D k) ≤ c := by
  have top : count (tier A D k) < 11 := by
    have := count_mono (S := tier A D k) (T := A) (fun _ h => h.1)
    omega
  have inc : count (tier A D (k+1)) < count (tier A D k) + 1 :=
    Nat.lt_succ_of_le (count_mono fun _ h => ⟨h.1,Nat.le_of_succ_le h.2⟩)
  have row := List.all_eq_true.mp (List.all_eq_true.mp check _ (List.mem_range.mpr top))
    _ (List.mem_range.mpr inc)
  rcases Bool.or_eq_true_iff.mp row with hit|ok
  · obtain ⟨⟨b,n⟩,mem,yes⟩ := List.any_eq_true.mp hit
    obtain ⟨bn,big,all⟩ := of_decide_eq_true yes
    obtain ⟨_,_,family,shape⟩ := extractShape f bn big all
    exact (no family size orderW b n mem shape).elim
  · exact of_decide_eq_true ok

private theorem excess_tiers (f : Family F A W D) :
    extra A D 3 = (count (tier A D 5) : Int) + count (tier A D 4) := by
  unfold extra over
  rw [← indicator, ← indicator, ← total_add]
  apply total_congr
  intro x
  by_cases ax : A x
  · have := f.small x ax
    simp only [keep,tier,ax,if_true,true_and]
    split <;> split <;> omega
  · simp [keep,tier,ax]

private theorem budget_tiers (f : Family F A W D) (a : count A = 10) :
    budget A D ≤ 20 + (count (tier A D 4) : Int) + count (tier A D 3) := by
  have eq : (20 : Int) = total (fun x => keep (A x) 2) := by rw [total_keep,a]; decide
  unfold budget over
  rw [eq, ← indicator, ← indicator, ← total_add, ← total_add]
  apply total_le
  intro x
  by_cases ax : A x
  · have := f.size x ax
    simp only [keep,tier,ax,if_true,true_and]
    split <;> split <;> omega
  · simp [keep,tier,ax]

private theorem no_five (f : Family F A W D) (a : count A = 10) :
    count (tier A D 5) = 0 := by
  apply count_empty
  rintro x ⟨ax,h⟩
  have := f.size x ax
  omega

theorem nine11 (tests : ShapeTests) (f : Family F A W D) (a : count A = 9)
    (z : count W = 11) : extra A D 3 ≤ 3 := by
  have := shapeLimit (w := 1) (c := 3) f a (by decide) z tests.nine11 (by decide)
  simp only [Nat.reduceAdd] at this
  rw [excess_tiers f]
  omega

theorem ten8 (tests : ShapeTests) (f : Family F A W D) (a : count A = 10)
    (z : count W = 8) : budget A D ≤ 24 := by
  have := shapeLimit (w := 1) (c := 4) f a (by decide) z tests.ten8 (by decide)
  simp only [Nat.reduceAdd] at this
  have := budget_tiers f a
  omega

theorem ten7 (tests : ShapeTests) (f : Family F A W D) (a : count A = 10)
    (z : count W = 7) : budget A D ≤ 30 := by
  have := shapeLimit (w := 1) (c := 10) f a (by decide) z tests.ten7 (by decide)
  simp only [Nat.reduceAdd] at this
  have := budget_tiers f a
  omega

theorem ten6 (tests : ShapeTests) (f : Family F A W D) (a : count A = 10)
    (z : count W = 6) : extra A D 3 ≤ 3 := by
  have := shapeLimit (w := 0) (c := 3) f a (by decide) z tests.ten6 (by decide)
  simp only [Nat.reduceAdd] at this
  rw [excess_tiers f,no_five f a]
  omega

theorem ten5 (tests : ShapeTests) (f : Family F A W D) (a : count A = 10)
    (z : count W = 5) : extra A D 3 ≤ 5 := by
  have := shapeLimit (w := 0) (c := 5) f a (by decide) z tests.ten5 (by decide)
  simp only [Nat.reduceAdd] at this
  rw [excess_tiers f,no_five f a]
  omega

/-- The one-four/nine-triple test cannot be dropped from this arithmetic. -/
theorem ten7_missing_joint : shapeCheck [(3,3),(2,6)] 1 10 = false := by decide

end Erdos151.Order67.Private41
