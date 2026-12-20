import order67_lean.private41.Family

/-! At degree twelve the two vertices in W and all double groups
determine two disjoint neighbourhoods in the same comparison. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41
open scoped Classical

variable {G Q F : Host} {Y A W : Set67} {D : V → Set67} {u v x : V}

/-- No independent pair can lie in W at degree twelve. -/
theorem Family.baseEdge (f : Family F A W D) (d : count A = 12) (z : count W = 2) :
    ∃ u v, W u ∧ W v ∧ F.adj u v := by
  apply Classical.byContradiction
  intro no
  have := f.base W (fun _ h => h) (fun i j hi hj e => no ⟨i,j,hi,hj,e⟩)
  omega

/-- If an endpoint misses a double, the endpoint and that group
give three independent vertices when only one anchor is omitted. -/
theorem Family.meetsDouble (f : Family F A W D) (d : count A = 12)
    (a : A x) (two : count (D x) = 2) (hu : W u) :
    ∃ y, D x y ∧ F.adj u y := by
  apply Classical.byContradiction
  intro no
  let S := fun y => y = u ∨ D x y
  have ind : Independent F S := by
    rintro i j (rfl|hi) (rfl|hj) e
    · exact F.loopless _ e
    · exact no ⟨j,hj,e⟩
    · exact no ⟨i,hi,F.symm e⟩
    · exact f.ind x a i j hi hj e
  have upper := f.bound (fun i => i = x) (fun _ e => e.symm ▸ a) S
    (fun y h => h.elim (fun e => .inl (e.symm ▸ hu)) (fun hy => .inr ⟨x,rfl,hy⟩)) ind
  have lower := count_lt (S := D x) (T := S) (fun _ h => .inr h)
    (v := u) (.inl rfl) (fun h => f.dis x u a h hu)
  rw [count_singleton] at upper
  omega

private theorem exhaustPair {S : Set67} (size : count S = 2)
    (hu : S u) (hv : S v) (ne : u ≠ v) : ∀ i, S i → i = u ∨ i = v := by
  let pair := fun i => i = u ∨ i = v
  have two := count_disjoint_le (S := fun i => i = u) (T := fun i => i = v) (U := pair)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ a b => ne (a.symm.trans b))
  rw [count_singleton,count_singleton] at two
  intro i hi
  apply Classical.byContradiction
  intro no
  have := count_lt (S := pair) (T := S)
    (fun _ h => h.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)) hi no
  omega

/-- The edges between W and a double form a perfect matching.
Both endpoint sets are exhausted and both other cross edges are absent. -/
theorem Family.doubleMatching (f : Family F A W D) (d : count A = 12)
    (z : count W = 2) (a : A x) (two : count (D x) = 2)
    (hu : W u) (hv : W v) (edge : F.adj u v) :
    (∀ i, W i → i = u ∨ i = v) ∧
    ∃ y t, D x y ∧ D x t ∧ y ≠ t ∧ (∀ i, D x i → i = y ∨ i = t) ∧
      F.adj u y ∧ F.adj v t ∧ ¬ F.adj u t ∧ ¬ F.adj v y := by
  obtain ⟨y,hy,uy⟩ := f.meetsDouble d a two hu
  obtain ⟨t,ht,vt⟩ := f.meetsDouble d a two hv
  have ut : ¬ F.adj u t := fun e => f.tf u v t ⟨edge,vt,F.symm e⟩
  have ne : y ≠ t := fun e => ut (e ▸ uy)
  exact ⟨exhaustPair z hu hv (fun e => F.loopless v (e ▸ edge)),y,t,hy,ht,ne,
    exhaustPair two hy ht ne,uy,vt,ut,fun e => f.tf u v y ⟨edge,e,F.symm uy⟩⟩

/-- Count distinct representatives without a choice of ordering. -/
private theorem countRepresented {I T : Set67}
    (hit : ∀ i, I i → ∃ y, T y ∧ D i y)
    (single : ∀ i j y, I i → I j → D i y → D j y → i = j) :
    count I ≤ count T := by
  let l := (List.finRange 67).filter fun i => decide (T i)
  have size : l.length = count T := rfl
  have bound := count_covered (S := I) l (fun y i => I i ∧ D i y) 1
    (by
      intro i hi
      obtain ⟨y,hy,h⟩ := hit i hi
      exact ⟨y,by simp [l,hy],hi,h⟩)
    (by
      intro y _
      by_cases existsI : ∃ i, I i ∧ D i y
      · obtain ⟨i,hi,h⟩ := existsI
        rw [← count_singleton i]
        exact count_mono fun j hj => single j i y hj.1 hi hj.2 h
      · rw [count_empty (fun i h => existsI ⟨i,h⟩)]
        exact Nat.zero_le _)
  rw [Nat.one_mul,size] at bound
  exact bound

def doubleSet (A : Set67) (D : V → Set67) (x : V) : Prop := A x ∧ count (D x) = 2

def doubleNear (F : Host) (A W : Set67) (D : V → Set67) (u y : V) : Prop :=
  zone W (doubleSet A D) D y ∧ F.adj u y

theorem Family.doubleBudget (f : Family F A W D) (d : count A = 12) :
    budget A D = 12 + (count (doubleSet A D) : Int) := by
  rw [show (12 : Int) = (count A : Int) by omega,← indicator,← indicator,← total_add]
  unfold budget over
  apply total_congr
  intro i
  by_cases a : A i
  · have := f.size i a
    simp [doubleSet,keep,a]
    split <;> omega
  · simp [doubleSet,keep,a]

/-- Each of the two open neighbourhoods has exactly one vertex
per double and the opposite endpoint of the edge in W. -/
theorem Family.doubleNearSize (f : Family F A W D) (d : count A = 12)
    (z : count W = 2) (hu : W u) (hv : W v) (uv : F.adj u v) :
    Independent F (doubleNear F A W D u) ∧
      count (doubleNear F A W D u) = 1 + count (doubleSet A D) := by
  let I := doubleSet A D
  let N := doubleNear F A W D u
  have ind : Independent F N := fun i j hi hj e => f.tf u i j ⟨hi.2,e,F.symm hj.2⟩
  have hi := f.bound I (fun _ h => h.1) N (fun _ h => h.1) ind
  let T := fun y => N y ∧ ¬ W y
  have rep : count I ≤ count T := by
    apply countRepresented (D := D)
    · intro x hx
      obtain ⟨_,y,_,hy,_,_,_,uy,_⟩ := f.doubleMatching d z hx.1 hx.2 hu hv uv
      exact ⟨y,⟨⟨.inr ⟨x,hx,hy⟩,uy⟩,f.dis x y hx.1 hy⟩,hy⟩
    · exact fun i j y a b => f.unique i j y a.1 b.1
  have lo := count_lt (S := T) (T := N) (fun _ h => h.1)
    (v := v) ⟨.inl hv,uv⟩ (fun h => h.2 hv)
  exact ⟨ind,show count N = 1 + count I by omega⟩

/-- Construct both choices with the same set of remaining anchors.
No restriction on the size of Y is used. -/
theorem doubles (f : Family F (Q.adj v) W D) (aug : Augment G F Y (Q.adj v) W D)
    (d : degree Q v = 12) (z : count W = 2) :
    ∃ t : Nat, budget (Q.adj v) D ≤ 12 + (t : Int) ∧ (11 ≤ t → DoubleTest G Q Y v) := by
  let I := doubleSet (Q.adj v) D
  let B := fun i => Q.adj v i ∧ ¬ I i
  let N := doubleNear F (Q.adj v) W D
  change count (Q.adj v) = 12 at d
  refine ⟨count I,Int.le_of_eq (f.doubleBudget d),?_⟩
  intro many
  have incl : ∀ i, I i → Q.adj v i := fun _ h => h.1
  have hi := count_disjoint_le (T := B) incl (fun _ h => h.1) (fun _ h k => k.2 h)
  have lo := count_cover_le (U := Q.adj v) (S := I) (T := B)
    (fun i h => (Classical.em (I i)).imp_right (fun n => ⟨h,n⟩))
  have choice (a b : V) (ha : W a) (hb : W b) (e : F.adj a b) :
      (∀ y, N a y → Y y) ∧ Safe G (fun i => B i ∨ N a i) ∧ 13 ≤ count B + count (N a) := by
    obtain ⟨ind,size⟩ := f.doubleNearSize d z ha hb e
    obtain ⟨sub,safe⟩ := aug I incl (N a) (fun _ h => h.1) ind
    change count (N a) = 1 + count I at size
    exact ⟨sub,safe,by omega⟩
  obtain ⟨a,b,ha,hb,e⟩ := f.baseEdge d z
  obtain ⟨l,left⟩ := choice a b ha hb e
  obtain ⟨r,right⟩ := choice b a hb ha (F.symm e)
  exact ⟨B,N a,N b,fun _ h => h.1,by omega,l,r,
    fun y h k => f.tf a b y ⟨e,k.2,F.symm h.2⟩,left,right⟩

/-- The two neighbourhoods force at most ten doubles and hence a
budget of at most 22, including an allowance for every empty group. -/
theorem tenDoubles (h4 : K4Free G) (cap : Cap G) (w : Witness G Q)
    (sub : ∀ y, Y y → outside Q y) (f : Family F (Q.adj v) W D)
    (aug : Augment G F Y (Q.adj v) W D) (d : degree Q v = 12) (z : count W = 2) :
    count (doubleSet (Q.adj v) D) ≤ 10 ∧ budget (Q.adj v) D ≤ 22 := by
  obtain ⟨_,bd,test⟩ := doubles f aug d z
  have bound := double_groups bd test h4 cap w sub d
  have eq := f.doubleBudget d
  exact ⟨by omega,bound⟩

end Erdos151.Order67.Private41
