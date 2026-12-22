import order67_lean.private41.Eleven
import order67_lean.private41.Ramsey

/-! The thirteen-position base at degree nine. Re-root at three private
positions. When no two have a common neighbour in W this gives a new family
on the missed set, with the three neighbourhoods as groups. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {F : Host} {A W T : Set67} {D : V → Set67}

/-- The range of the three new groups can be padded by unused indices.
These indices play no role except to express the independence allowance. -/
private theorem extendThree (t : count T = 3) :
    ∃ B : Set67, (∀ u, T u → B u) ∧ count B = 11 := by
  have sum := count_cover_le (U := fun _ => True) (S := T) (T := fun u => ¬ T u)
    (fun i _ => Classical.em (T i))
  rw [count_all] at sum
  rw [t] at sum
  have enough : 8 ≤ count (fun u => ¬ T u) :=
    Nat.le_trans (by decide : 8 ≤ 64) (Nat.sub_le_iff_le_add'.mpr sum)
  obtain ⟨E,out,n⟩ := select enough
  let B := fun u => T u ∨ E u
  have lo := count_disjoint_le (S := T) (T := E) (U := B)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun u ht he => out u he ht)
  have hi := count_cover_le (U := B) (S := T) (T := E) (fun _ h => h)
  exact ⟨B,fun _ h => .inl h,by omega⟩

def missed (F : Host) (W T : Set67) : Set67 :=
  fun y => W y ∧ ∀ u, T u → ¬ F.adj y u

def tripleMasks (F : Host) (W T : Set67) (u y : V) : Prop :=
  T u ∧ W y ∧ F.adj y u

/-- S in the new comparison can be enlarged by every unused member of T.
The old one-group test then gives all the simultaneous tests on the new base. -/
theorem familyOnMisses (f : Family F A W D) (a : count A = 9) {x : V}
    (ax : A x) (sub : ∀ u, T u → D x u) (t : count T = 3)
    (sep : ∀ y, W y → into F T y ≤ 1) :
    ∃ B : Set67, (∀ u, T u → B u) ∧ count B = 11 ∧
      Family F B (missed F W T) (tripleMasks F W T) := by
  obtain ⟨B,inc,n⟩ := extendThree t
  refine ⟨B,inc,n,f.tf,fun u y _ h k => k.2 u h.1 h.2.2,?_,?_,?_,?_⟩
  · intro u v y _ _ h k
    exact one (A := fun i => T i ∧ F.adj y i) (sep y h.2.1) ⟨h.1,h.2.2⟩ ⟨k.1,k.2.2⟩
  · intro u _ i j hi hj e
    exact f.tf i j u ⟨e,hj.2.2,F.symm hi.2.2⟩
  · intro u _
    have := f.base (tripleMasks F W T u) (fun _ h => h.2.1)
      (fun i j hi hj e => f.tf i j u ⟨e,hj.2.2,F.symm hi.2.2⟩)
    omega
  intro I _ S inS free
  let R := fun u => T u ∧ ¬ I u
  let U := fun y => S y ∨ R y
  have sw (y) (h : S y) : W y := by
    rcases inS y h with m|⟨_,_,d⟩
    · exact m.1
    · exact d.2.1
  have avoid (y u) (h : S y) (r : R u) (e : F.adj y u) : False := by
    rcases inS y h with m|⟨v,i,d⟩
    · exact m.2 u r.1 e
    · have eq : v = u := one (A := fun z => T z ∧ F.adj y z) (sep y d.2.1)
        ⟨d.1,d.2.2⟩ ⟨r.1,e⟩
      exact r.2 (eq ▸ i)
  have ind : Independent F U := by
    rintro i j (hi|hi) (hj|hj) e
    · exact free _ _ hi hj e
    · exact avoid i j hi hj e
    · exact avoid j i hj hi (F.symm e)
    · exact f.ind x ax i j (sub i hi.1) (sub j hj.1) e
  have lim := f.bound (fun i => i = x) (fun _ e => e.symm ▸ ax) U
    (fun i h => h.elim (fun s => .inl (sw i s)) (fun r => .inr ⟨x,rfl,sub i r.1⟩)) ind
  rw [count_singleton] at lim
  have low := count_disjoint_le (S := S) (T := R) (U := U)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun i s r => f.dis x i ax (sub i r.1) (sw i s))
  have cover := count_cover_le (U := T) (S := I) (T := R)
    (fun i h => (Classical.em (I i)).imp_right fun no => ⟨h,no⟩)
  omega

/-- Sum each group once. The conclusion does not require being a
neighbourhood of a distinguished vertex. -/
theorem zoneCard (f : Family F A W D) (sub : ∀ i, T i → A i) :
    (count (zone W T D) : Int) =
      count W + over T (fun i => (count (D i) : Int)) := by
  unfold over
  simp only [← indicator,take_out]
  rw [transpose (fun i y => keep (T i) (keep (D i y) 1)),← total_add]
  apply total_congr
  intro y
  let U := fun i => T i ∧ D i y
  have eq : total (fun i => keep (T i) (keep (D i y) 1)) = (count U : Int) := by
    rw [← indicator]
    apply total_congr
    intro i
    simp only [keep,U]
    grind
  rw [eq]
  by_cases h : ∃ i, U i
  · obtain ⟨i,t,d⟩ := h
    have singleton : U = fun j => j = i := by
      funext j
      exact propext ⟨fun s => f.unique j i y (sub j s.1) (sub i t) s.2 d,
        fun e => e.symm ▸ (show U i from ⟨t,d⟩)⟩
    have yes : zone W T D y := .inr ⟨i,t,d⟩
    simp [keep,singleton,count_singleton,yes,f.dis i y (sub i t) d]
  · have empty := count_empty (S := U) fun i s => h ⟨i,s⟩
    have same : zone W T D y ↔ W y := ⟨fun s => s.resolve_right h,.inl⟩
    simp [same,empty]

/-- The new three classes plus the missed set recover exactly W. -/
theorem masksCover (F : Host) (W T : Set67) :
    zone (missed F W T) T (tripleMasks F W T) = W := by
  funext y
  apply propext
  constructor
  · rintro (m|⟨_,_,p⟩)
    · exact m.1
    · exact p.2.1
  intro wy
  by_cases h : ∃ u, T u ∧ F.adj y u
  · obtain ⟨u,t,e⟩ := h
    exact .inr ⟨u,t,t,wy,e⟩
  · exact .inl ⟨wy,fun u t e => h ⟨u,t,e⟩⟩

/-- If the three classes cover all but C of the thirteen vertices, some
class is full. At least four missed vertices remain. -/
private theorem fullClass (f : Family F A W D) (a : count A = 11) (t : count T = 3)
    (sub : ∀ i, T i → A i) (z : count (zone W T D) = 13) :
    4 ≤ count W ∧ ∃ i, T i ∧ count (D i) = 3 := by
  have small := w2 f.tf (W := W) (fun S s b => by have := f.base S s b; omega)
  have card := zoneCard f sub
  have h (k : Nat) (lim : ∀ i, T i → count (D i) ≤ k) :
      over T (fun i => (count (D i) : Int)) ≤ (count T : Int)*k := by
    rw [← total_keep]
    apply total_le
    intro i
    by_cases hi : T i
    · simp [keep,hi,lim i hi]
    · simp [keep,hi]
  constructor
  · have := h 3 (fun i hi => by have := f.size i (sub i hi); omega)
    omega
  · apply Classical.byContradiction
    intro none
    have := h 2 (fun i hi => by
      have := f.size i (sub i hi)
      have ne : count (D i) ≠ 3 := fun e => none ⟨i,hi,e⟩
      omega)
    omega

/-- In a three-member class every missed position needs a neighbour.
At least one position needs two by the injection in saturatedSingles.
Adding this extra edge to the degree requirement inside the missed set
forces a vertex of degree at least five in the thirteen-position base. -/
theorem degreeFive (f : Family F A W D) (a : count A = 11) (t : count T = 3)
    (sub : ∀ i, T i → A i) (z : count (zone W T D) = 13) :
    ∃ y, W y ∧ 5 ≤ into F (zone W T D) y := by
  obtain ⟨lo,i,ti,triple⟩ := fullClass f a t sub z
  have double : ∃ y, W y ∧ 2 ≤ into F (D i) y := by
    apply Classical.byContradiction
    intro no
    have le := saturatedSingles f (sub i ti) (by omega)
    have := count_mono (S := W) (T := fun y => W y ∧ into F (D i) y ≤ 1)
      (fun y wy => ⟨wy,by have : ¬ 2 ≤ into F (D i) y := fun h => no ⟨y,wy,h⟩; omega⟩)
    omega
  obtain ⟨y,wy,d⟩ := double
  have bound (j : V) (hj : T j) : count (D j) ≤ 2 + into F (D j) y := by
    have := f.size j (sub j hj)
    by_cases size : count (D j) = 3
    · have h := saturatedExchange f (sub j hj) (by omega)
        (S := fun u => u = y) (R := fun v => D j v ∧ F.adj y v)
        (fun _ e => e.symm ▸ wy) (by rintro u v rfl rfl; exact F.loopless _)
        (fun u v eq hv e => ⟨hv,eq ▸ e⟩)
      rw [count_singleton] at h
      change 1 ≤ into F (D j) y at h
      rw [size]
      exact Nat.add_le_add_left h 2
    · omega
  have sum : over T (fun j => (count (D j) : Int)) + (count (fun j => j = i) : Int) ≤
      (count T : Int) * 2 + over T (fun j => (into F (D j) y : Int)) := by
    rw [← total_keep,← indicator]
    unfold over
    rw [← total_add,← total_add]
    apply total_le
    intro j
    by_cases eq : j = i
    · subst j
      simp [keep,ti]
      omega
    by_cases hj : T j
    · have := bound j hj
      simp [keep,hj,eq]
      omega
    · simp [keep,hj,eq]
  rw [count_singleton] at sum
  have := zoneCard f sub
  have := f.into_zone sub y
  have := degree2 f.tf (W := W) (fun S s b => by have := f.base S s b; omega) wy
  exact ⟨y,wy,by omega⟩

/-- Each vertex of W has four neighbours there, leaving at most one
neighbour in any one group. Applying the new family to any triple of
a group therefore contradicts the degree bound in W. -/
theorem thirteenGroup (f : Family F A W D) (a : count A = 9) (z : count W = 13)
    (x : V) (ax : A x) : count (D x) ≤ 2 := by
  have bound (S : Set67) (s : ∀ y, S y → W y) (b : Independent F S) :
      count S ≤ 4 := by have := f.base S s b; omega
  apply Classical.byContradiction
  intro large
  obtain ⟨T,sub,t⟩ := select (P := D x) (k := 3) (by omega)
  have sep (y : V) (wy : W y) : into F T y ≤ 1 := by
    let I := fun i => i = x
    let N := fun j => zone W I D j ∧ F.adj y j
    have lim := f.bound I (fun _ e => e.symm ▸ ax) N (fun _ h => h.1)
      (fun i j hi hj e => f.tf y i j ⟨hi.2,e,F.symm hj.2⟩)
    have low : into F W y + into F T y ≤ count N := by
      apply count_disjoint_le
      · exact fun _ h => ⟨.inl h.1,h.2⟩
      · exact fun j h => ⟨.inr ⟨x,rfl,sub j h.1⟩,h.2⟩
      · exact fun j h k => f.dis x j ax (sub j k.1) h.1
    have := degree4 f.tf bound wy
    have : count I = 1 := count_singleton x
    omega
  obtain ⟨B,inc,n,g⟩ := familyOnMisses f a ax sub t sep
  obtain ⟨y,_,d⟩ := degreeFive g n t inc (by rw [masksCover,z])
  rw [masksCover] at d
  have := degree_top f.tf bound y
  omega

theorem thirteen (f : Family F A W D) (a : count A = 9) (z : count W = 13) :
    budget A D ≤ 18 := by
  have h : budget A D ≤ total (fun x => keep (A x) 2) := by
    unfold budget over
    apply total_le
    intro x
    by_cases ax : A x
    · have := thirteenGroup f a z x ax
      simp [keep,ax]
      omega
    · simp [keep,ax]
  rw [total_keep,a] at h
  exact h

end Erdos151.Order67.Private41
