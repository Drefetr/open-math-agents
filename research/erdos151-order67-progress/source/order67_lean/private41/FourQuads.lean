import order67_lean.private41.Quad
import order67_lean.private41.Joint

/-! Necessary row and base tests for four quads on six positions.
Fixing one base point consumes a unit of independence and shrinks all
the groups in the same comparison. The remaining base and groups
still satisfy the simultaneous independence test. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {F : Host} {A W I : Set67} {D : V → Set67} {y : V}

/-- The old group after the independent selection of y. -/
def restGroup (F : Host) (A : Set67) (D : V → Set67) (y x u : V) : Prop :=
  A x ∧ D x u ∧ ¬ F.adj y u

/-- The extra index is empty. It records the one position already chosen
and requires no assumption about whether the indices lie in W. -/
theorem familyAfter (f : Family F A W D) (small : count A < 67) (wy : W y) :
    ∃ B : Set67, (∀ x, A x → B x) ∧ count B = count A + 1 ∧
      Family F B (remote F W y) (restGroup F A D y) := by
  have fresh : ∃ b, ¬ A b := by
    apply Classical.byContradiction
    intro no
    have h := count_mono (S := fun _ => True) (T := A)
      (fun b _ => Classical.byContradiction fun ab => no ⟨b,ab⟩)
    rw [count_all] at h
    omega
  obtain ⟨b,ab⟩ := fresh
  let B := fun x => A x ∨ x = b
  have low := count_lt (S := A) (T := B) (fun _ h => .inl h) (.inr rfl : B b) ab
  have high := count_cover_le (U := B) (S := A) (T := fun x => x = b) (fun _ h => h)
  rw [count_singleton] at high
  refine ⟨B,fun _ h => .inl h,by omega,f.tf,?_,?_,?_,?_,?_⟩
  · exact fun x u _ d h => f.dis x u d.1 d.2.1 h.1
  · exact fun x i u _ _ d e => f.unique x i u d.1 e.1 d.2.1 e.2.1
  · exact fun x _ i j d e => f.ind x d.1 i j d.2.1 e.2.1
  · intro x _
    by_cases a : A x
    · exact Nat.le_trans (count_mono fun _ h => h.2.1) (f.small x a)
    · rw [count_empty (fun _ h => a h.1)]
      decide
  intro J _ S inc free
  let U := fun u => S u ∨ u = y
  let K := fun x => A x ∧ J x
  have avoid (u) (su : S u) : u ≠ y ∧ ¬ F.adj y u := by
    rcases inc u su with r|⟨x,_,d⟩
    · exact r.2
    · exact ⟨fun e => f.dis x u d.1 d.2.1 (e.symm ▸ wy),d.2.2⟩
  have ind : Independent F U := by
    rintro i j (hi|rfl) (hj|rfl)
    · exact free _ _ hi hj
    · exact fun e => (avoid _ hi).2 (F.symm e)
    · exact (avoid _ hj).2
    · exact F.loopless _
  have bound := f.bound K (fun _ h => h.1) U (by
    rintro u (h|rfl)
    · rcases inc u h with r|⟨x,j,d⟩
      · exact .inl r.1
      · exact .inr ⟨x,⟨d.1,j⟩,d.2.1⟩
    · exact .inl wy) ind
  have := count_lt (S := S) (T := U) (fun _ h => .inl h) (.inr rfl : U y)
    (fun h => (avoid y h).1 rfl)
  have := count_mono (S := K) (T := J) (fun _ h => h.2)
  omega

theorem restCount (F : Host) (A : Set67) (D : V → Set67) {x : V} (ax : A x) (y : V) :
    count (restGroup F A D y x) + into F (D x) y = count (D x) := by
  unfold into
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.2.1) (fun _ h => h.1) (fun _ h k => h.2.2 k.2)
  · exact count_cover_le (fun u h => (Classical.em (F.adj y u)).symm.imp
      (fun n => ⟨ax,h,n⟩) (fun e => ⟨h,e⟩))

namespace FourQuads

/-- All groups in I are saturated, even when others are smaller. -/
structure Row (F : Host) (A W I : Set67) (D : V → Set67) : Prop where
  fam : Family F A W D
  size : count A = 10
  six : count W = 6
  sub : ∀ x, I x → A x
  four : count I = 4
  quads : ∀ x, I x → count (D x) = 4

def single (F : Host) (I : Set67) (D : V → Set67) (y x : V) : Prop :=
  I x ∧ into F (D x) y ≤ 1

/-- Charge at least k on each of a set of saturated groups. -/
theorem costLimit (f : Family F A W D) (sub : ∀ x, I x → A x)
    (k : Int) (full : ∀ x, I x → count A + count (D x) = 14)
    (large : ∀ x, I x → k ≤ (count W : Int) - count (D x)) :
    (count I : Int) * k ≤
      (count W : Int) * (13 - (count A : Int)) - 2 * edges (cut F W) := by
  have bound := charges f
  rw [deficit_eq] at bound
  apply Int.le_trans _ bound
  rw [← total_keep]
  apply total_le
  intro x
  by_cases h : I x
  · simp only [keep,if_pos h,if_pos (sub x h)]
    exact Int.le_trans (large x h) (saturatedCost f (sub x h) (full x h))
  · have := cost_nonneg F W (D x)
    simp only [keep,if_neg h]
    split <;> omega

namespace Row

variable (r : Row F A W I D)
include r

theorem upper : edges (cut F W) ≤ 5 := by
  have a := r.size
  have z := r.six
  have m := r.four
  have h := costLimit r.fam r.sub 2 (fun x i => by rw [a,r.quads x i])
    (fun x i => by rw [z,r.quads x i]; decide)
  rw [a,z,m] at h
  omega

/-- Every nonsingle pays at least one at y. -/
theorem manySingles (y : V) :
    into F W y + 1 ≤ count (single F I D y) := by
  have h : (count I : Int) - count (single F I D y) ≤
      over A (fun x => max 0 ((into F (D x) y : Int) - 1)) := by
    rw [← indicator,← indicator,← total_sub]
    apply total_le
    intro x
    by_cases i : I x
    · simp only [keep,single,i,true_and,if_true,if_pos (r.sub x i)]
      split <;> omega
    · simp only [keep,single,i,false_and,if_false]
      split <;> omega
  have := charge r.fam y
  have := r.size
  have := r.four
  omega

/-- Forcing y first leaves a full triple for every single at y.
Use their costs on the same residual base. -/
theorem after (wy : W y) :
    (count (single F I D y) : Int) * ((count (remote F W y) : Int) - 3) ≤
      (count (remote F W y) : Int) * 2 - 2 * edges (cut F (remote F W y)) := by
  have a := r.size
  obtain ⟨B,inc,n,g⟩ := familyAfter r.fam (by omega) wy
  have sub (x) (h : single F I D y x) := inc x (r.sub x h.1)
  have three (x) (h : single F I D y x) : count (restGroup F A D y x) = 3 := by
    have := restCount F A D (r.sub x h.1) y
    have := g.size x (sub x h)
    have := h.2
    have := r.quads x h.1
    omega
  have hi := costLimit g sub ((count (remote F W y) : Int) - 3)
    (fun x i => by rw [n,a,three x i]) (fun x i => by rw [three x i]; exact Int.le_refl _)
  rw [n,a] at hi
  exact hi

theorem noIsolate (wy : W y) : 1 ≤ into F W y := by
  apply Nat.le_of_not_lt
  intro low
  have z := r.six
  have := remote_count F wy
  have size : count (remote F W y) = 5 := by omega
  have a := r.size
  have lo := edgeAtLeast (F := F) (W := remote F W y) (k := 2) (fun i hi => by
    have := degree2 r.fam.tf (remote_bound
      (fun S sub ind => by have := r.fam.base S sub ind; omega) wy) hi
    omega)
  have hi := r.after wy
  have := r.manySingles y
  rw [size] at hi lo
  omega

theorem lower : 3 ≤ edges (cut F W) := by
  have h := edgeAtLeast (F := F) (W := W) (k := 1) fun _ h => r.noIsolate h
  rw [r.six] at h
  omega

/-- A leaf y and its neighbour u constrain the edge count, including
the number of groups that hit y once. In particular a five-edge base
cannot contain an isolated edge. -/
theorem leaf (wy : W y) (deg : into F W y = 1) {u : V} (wu : W u) (e : F.adj y u) :
    2 ≤ count (single F I D y) ∧
    (count (single F I D y) : Int) + 2 * edges (cut F W) ≤ 8 + 2 * (into F W u : Int) := by
  have z := r.six
  have := remote_count F wy
  have size : count (remote F W y) = 4 := by omega
  have hi := r.after wy
  rw [size] at hi
  have id := remoteEdges r.fam.tf wy
  have h (v : V) (hv : W v ∧ F.adj y v) : (into F W v : Int) = into F W u := by
    have eq : v = u := one (A := fun i => W i ∧ F.adj y i) (Nat.le_of_eq deg) hv ⟨wu,e⟩
    rw [eq]
  rw [Eighteen.constSum h] at id
  change _ = _ + (into F W y : Int) * _ at id
  rw [deg] at id
  have := r.manySingles y
  omega

end Row

def leafSet (F : Host) (W : Set67) (i : V) : Prop := W i ∧ into F W i = 1
def core (F : Host) (W : Set67) (i : V) : Prop := W i ∧ into F W i ≥ 2
def centre (F : Host) (W : Set67) (i : V) : Prop := W i ∧ into F W i = 3

namespace Row

variable (r : Row F A W I D)
include r

theorem atMostThree (u : V) : into F W u ≤ 3 :=
  degree_top r.fam.tf (fun S sub ind => by
    have := r.fam.base S sub ind
    have := r.size
    omega) u

/-- Two leaves sharing a neighbour would augment a nonedge among the
other three vertices to an independent four. -/
theorem noFork (wu : W y) : into F (leafSet F W) y ≤ 1 := by
  let L := fun i => leafSet F W i ∧ F.adj y i
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨P,lp,n⟩ := select (P := L) (k := 2) bad
  have only (i : V) (pi : P i) (j : V) (wj : W j) (e : F.adj i j) : j = y :=
    one (A := fun k => W k ∧ F.adj i k) (Nat.le_of_eq (lp i pi).1.2)
      ⟨wj,e⟩ ⟨wu,F.symm (lp i pi).2⟩
  let V' := fun i => W i ∧ ¬ P i
  let R := fun i => V' i ∧ i ≠ y
  have lim := count_cover_le (U := W) (S := P) (T := V')
    (fun i h => (Classical.em (P i)).imp_right fun no => ⟨h,no⟩)
  have lim' := count_cover_le (U := V') (S := fun i => i = y) (T := R)
    (fun i h => (Classical.em (i = y)).imp_right fun ne => ⟨h,ne⟩)
  rw [count_singleton] at lim'
  have := r.six
  have four (S : Set67) (s : ∀ i, S i → R i) (ind : Independent F S) : count S ≤ 1 := by
    let U := fun i => P i ∨ S i
    have join : Independent F U := by
      rintro i j (p|i') (q|j') e
      · have eq := only i p j (lp j q).1.1 e
        exact F.loopless y (eq ▸ (lp j q).2)
      · exact (s j j').2 (only i p j (s j j').1.1 e)
      · exact (s i i').2 (only j q i (s i i').1.1 (F.symm e))
      · exact ind _ _ i' j' e
    have upper := r.fam.base U (fun i h => h.elim (fun p => (lp i p).1.1)
      (fun t => (s i t).1.1)) join
    have low := count_disjoint_le (S := P) (T := S) (U := U)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun i p j => (s i j).1.2 p)
    have := r.size
    omega
  have := w1 r.fam.tf four
  omega

theorem noCentreFour (m : edges (cut F W) ≤ 4) : count (centre F W) = 0 := by
  apply count_empty
  intro y hy
  have rem := remote_count F hy.1
  have : count (remote F W y) = 2 := by rw [r.six] at rem; have := hy.2; omega
  let N := fun j => W j ∧ F.adj y j
  let L := fun j => N j ∧ 1 < into F W j
  have cover := count_cover_le (U := N) (S := fun j => leafSet F W j ∧ F.adj y j) (T := L)
    (fun j h => by
      have := r.noIsolate h.1
      by_cases d : into F W j = 1
      · exact .inl ⟨⟨h.1,d⟩,h.2⟩
      · exact .inr ⟨h,by omega⟩)
  change count N ≤ into F (leafSet F W) y + count L at cover
  have n : count N = 3 := hy.2
  have low := sumIntoPlus (k := 1) (fun j wj => r.noIsolate (y := j) wj) N L
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.2)
  have eq := remoteEdges r.fam.tf hy.1
  change _ = edges (cut F (remote F W y)) + over N _ at eq
  have nn : 0 ≤ edges (cut F (remote F W y)) := by unfold edges; omega
  have := r.noFork hy.1
  omega

theorem fewLeaves (m : edges (cut F W) = 5) : count (leafSet F W) ≤ 3 := by
  let L := leafSet F W
  let H := core F W
  have matchL (i : V) (li : L i) : into F H i = 1 := by
    have eq : (fun j => H j ∧ F.adj i j) = (fun j => W j ∧ F.adj i j) := by
      funext j
      refine propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ?_⟩
      have := r.leaf li.1 li.2 h.1 h.2
      exact ⟨⟨h.1,by omega⟩,h.2⟩
    unfold into
    rw [eq]
    exact li.2
  have low := Eighteen.constSum (S := L) (f := fun i => (into F H i : Int)) (k := 1)
    (fun i li => by rw [matchL i li]; rfl)
  have high := Eighteen.sumCap (S := H) (f := fun i => (into F L i : Int)) (k := 1)
    (fun _ h => Int.ofNat_le.mpr (r.noFork h.1))
  rw [swap] at low
  have sep := count_disjoint_le (S := L) (T := H) (U := W) (fun _ h => h.1)
    (fun _ h => h.1) (fun _ a b => by have := a.2; have := b.2; omega)
  have := r.six
  change count L ≤ 3
  omega

/-- The three-edge case is regular. At four edges no vertex can have
degree three. At five edges each leaf uses a different non-leaf. -/
theorem degreeCounts :
    let m := edges (cut F W)
    let l := count (leafSet F W)
    let c := count (centre F W)
    (m = 3 ∧ l = 6 ∧ c = 0) ∨ (m = 4 ∧ l = 4 ∧ c = 0) ∨
    (m = 5 ∧ l = 2 ∧ c = 0) ∨ (m = 5 ∧ l = 3 ∧ c = 1) := by
  have eq : over W (fun i => (into F W i : Int)) + count (leafSet F W) =
      (count W : Int)*2 + count (centre F W) := by
    rw [← total_keep,← indicator,← indicator]
    unfold over
    rw [← total_add,← total_add]
    apply total_congr
    intro y
    by_cases wy : W y
    · have := r.noIsolate wy
      have := r.atMostThree y
      simp only [keep,leafSet,centre,wy,if_true,true_and]
      split <;> split <;> omega
    · simp [keep,leafSet,centre,wy]
  rw [countIntoSum,r.six] at eq
  have := r.lower
  have := r.upper
  have := r.noCentreFour
  have := r.fewLeaves
  dsimp only
  omega

/-- Equality of the total charge at five edges forces the minimum
charge at each of the four groups and all the room inequalities on W. -/
theorem fiveTight (m : edges (cut F W) = 5) :
    (∀ x, I x → cost F W (D x) = 2) ∧
    ∀ y, W y → used F A D y = 3 - (into F W y : Int) := by
  let c := fun x => cost F W (D x)
  let g := fun x => keep (I x) 2
  have ge (x) (_ : A x) : g x ≤ c x := by
    by_cases h : I x
    · have b := saturatedCost r.fam (r.sub x h) (by rw [r.size,r.quads x h])
      rw [r.six,r.quads x h] at b
      simpa [g,c,keep,h] using b
    · simpa [g,c,keep,h] using cost_nonneg F W (D x)
  have lo : over A g = 8 := by
    have eq : over A g = total (fun x => keep (I x) 2) := by
      apply total_congr
      intro x
      by_cases h : I x
      · simp [g,keep,h,r.sub x h]
      · simp [g,keep,h]
    rw [eq,total_keep,r.four]
    decide
  have hi := charges r.fam
  rw [deficit_eq,m,r.six,r.size] at hi
  constructor
  · intro x ix
    have eq := Eighteen.tight ge (by rw [lo]; exact hi) x (r.sub x ix)
    simpa [c,g,keep,ix] using eq.symm
  intro y wy
  have eq : over W (used F A D) = over A c := by
    unfold used c cost over
    simp only [take_out]
    rw [transpose]
    refine total_congr fun i => total_congr fun j => ?_
    by_cases h : A i <;> by_cases w : W j <;> simp [keep,h,w]
  have ll : over A g ≤ over A c := by
    apply total_le
    intro x
    by_cases ax : A x
    · simp only [keep,if_pos ax]
      exact ge x ax
    · simp [keep,ax]
  have tight := Eighteen.tight (S := W) (f := used F A D)
    (fun i _ => charge r.fam i)
    (by rw [deficit_eq,m,r.six,r.size,eq]; omega) y wy
  rw [r.size] at tight
  exact tight

theorem singlesAtFive (m : edges (cut F W) = 5) (x : V) (ix : I x) :
    count (fun y => W y ∧ into F (D x) y ≤ 1) = 4 := by
  have low := keep_single_cost F W (D x)
  have high := saturatedSingles r.fam (r.sub x ix) (by rw [r.size,r.quads x ix])
  rw [r.six,(r.fiveTight m).1 x ix] at low
  rw [r.quads x ix] at high
  omega

end Row

theorem Row.hitSizes (r : Row F A W I D) (m : edges (cut F W) = 5)
    (x : V) (ix : I x) (y : V) (wy : W y) :
    1 ≤ into F (D x) y ∧ into F (D x) y ≤ 2 := by
  have pos := restCount F A D (r.sub x ix) y
  obtain ⟨B,inc,n,g⟩ := familyAfter r.fam (by rw [r.size]; decide) wy
  have := g.size x (inc x (r.sub x ix))
  have := r.quads x ix
  have := r.size
  refine ⟨by omega,?_⟩
  let S := fun i => W i ∧ into F (D x) i ≤ 1
  have low (i) (wi : W i) :
      1 - keep (S i) 1 ≤ max 0 ((into F (D x) i : Int) - 1) := by
    simp [S,keep,wi]
    split <;> omega
  have eq : over W (fun i => 1 - keep (S i) 1) = 2 := by
    have h : over W (fun i => 1 - keep (S i) 1) = (count W : Int) - count S := by
      rw [← indicator,← indicator,← total_sub]
      apply total_congr
      intro i
      by_cases wi : W i <;> simp [S,keep,wi]
    rw [h,r.six,show count S = 4 from r.singlesAtFive m x ix]
    decide
  have hi := Eighteen.tight low (by rw [eq]; exact Int.le_of_eq ((r.fiveTight m).1 x ix)) y wy
  unfold keep at hi
  split at hi <;> omega

/-- The proposed residual test uses the same W, the same masks, and one
simultaneous set of minimal cross edges from Joint. All statements in this
record are invariant under changes to the group-to-group edges. -/
structure Sparse (F : Host) (A W I : Set67) (D : V → Set67) : Prop where
  degrees :
    let m := edges (cut F W)
    let l := count (leafSet F W)
    let c := count (centre F W)
    (m = 3 ∧ l = 6 ∧ c = 0) ∨ (m = 4 ∧ l = 4 ∧ c = 0) ∨
    (m = 5 ∧ l = 2 ∧ c = 0) ∨ (m = 5 ∧ l = 3 ∧ c = 1)
  minDeg : ∀ y, W y → 1 ≤ into F W y
  maxDeg : ∀ y, W y → into F W y ≤ 3
  noFork : ∀ y, W y → into F (leafSet F W) y ≤ 1
  leaf : ∀ y, W y → into F W y = 1 → ∀ u, W u → F.adj y u →
    2 ≤ count (single F I D y) ∧
    (count (single F I D y) : Int) + 2 * edges (cut F W) ≤ 8 + 2 * (into F W u : Int)
  tight : edges (cut F W) = 5 →
    (∀ x, I x → count (fun y => W y ∧ into F (D x) y ≤ 1) = 4) ∧
    (∀ x, I x → ∀ y, W y → 1 ≤ into F (D x) y ∧ into F (D x) y ≤ 2) ∧
    (∀ y, W y → used F A D y = 3 - (into F W y : Int))

theorem Row.sparse (r : Row F A W I D) : Sparse F A W I D :=
  ⟨r.degreeCounts,fun _ h => r.noIsolate h,fun i _ => r.atMostThree i,
   fun _ h => r.noFork h,fun _ h e _ j => r.leaf h e j,
   fun m => ⟨r.singlesAtFive m,r.hitSizes m,(r.fiveTight m).2⟩⟩

theorem Sparse.transfer {M : Host} (s : Sparse F A W I D) (le : Sub M F) (fix : Fixed F M W) :
    Sparse M A W I D := by
  have same (y) (wy : W y) (S : Set67) : into M S y = into F S y := by
    exact congrArg count (funext fun i => propext
      ⟨fun h => ⟨h.1,le h.2⟩,fun h => ⟨h.1,fix y i wy h.2⟩⟩)
  have cutEq : cut M W = cut F W :=
    Graph.ext (fun _ _ h => ⟨le h.1,h.2⟩) (fun i j h => ⟨fix i j h.2.1 h.1,h.2⟩)
  have ls : leafSet M W = leafSet F W := by
    funext i
    by_cases h : W i <;> simp [leafSet,h,same]
  have cs : centre M W = centre F W := by
    funext i
    by_cases h : W i <;> simp [centre,h,same]
  constructor
  · rw [cutEq,ls,cs]
    exact s.degrees
  · intro y wy
    rw [same y wy]
    exact s.minDeg y wy
  · intro y wy
    rw [same y wy]
    exact s.maxDeg y wy
  · intro y wy
    rw [same y wy,ls]
    exact s.noFork y wy
  · intro y wy d u wu e
    have si : single M I D y = single F I D y := by
      funext i
      simp only [single,same y wy]
    rw [si,cutEq,same u wu]
    exact s.leaf y wy (by rwa [← same y wy]) u wu (le e)
  · intro m
    obtain ⟨h,k,t⟩ := s.tight (by rwa [← cutEq])
    refine ⟨?_,?_,?_⟩
    · intro x ix
      rw [← h x ix]
      apply congrArg count
      funext y
      by_cases wy : W y <;> simp [wy,same]
    · intro x ix y wy
      rw [same y wy]
      exact k x ix y wy
    · intro y wy
      rw [same y wy,← t y wy]
      simp only [used,same y wy]

def SparseTest : Prop :=
  ∀ {M : Host} {A W I : Set67} {D : V → Set67}, Candidate M A W D →
    count A = 10 → count W = 6 → (∀ x, I x → A x) → count I = 4 →
    (∀ x, I x → count (D x) = 4) → (∀ x, ¬ I x → count (D x) = 0) →
    Sparse M A W I D → False

theorem excludes (test : SparseTest) : Excludes 10 6 3 [(4,4)] := by
  intro F A W D f a z b n mem shape
  obtain ⟨I,J,ij,ja,bi,nj,quads,_,empty⟩ := shape
  simp at mem
  have sub (x) (ix : I x) := ja x (ij x ix)
  have row : Row F A W I D := ⟨f,a,z,sub,by omega,quads⟩
  obtain ⟨M,le,fix,c⟩ := minimisePairs f
  apply test c a z sub row.four quads _ (row.sparse.transfer le fix)
  intro x hx
  apply empty
  intro jx
  have := count_lt ij jx hx
  omega

theorem ofJoint (test : JointTest 10 6 3 [(4,4)]) : SparseTest := by
  intro M A W I D c a z sub n big empty _
  exact test c a z 4 4 (by simp)
    ⟨I,I,fun _ h => h,sub,n,n,big,fun _ h no => (no h).elim,empty⟩

end FourQuads
end Erdos151.Order67.Private41
