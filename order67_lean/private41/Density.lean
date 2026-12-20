import order67_lean.private41.Family
import order67_lean.private41.Ramsey
import order67_lean.private41.Thirteen

/-! Local degree sums in a triangle-free comparison.
A vertex of minimum possible degree leaves a large graph with one less
unit of independence. The edges removed are exactly those counted
at the vertex's neighbours. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {F : Host} {W : Set67}

theorem countIntoSum (F : Host) (W : Set67) :
    over W (fun y => (into F W y : Int)) = 2 * edges (cut F W) := restricted_sum F W

theorem sumIntoMin {k : Nat} (lo : ∀ y, W y → k ≤ into F W y) (S : Set67)
    (sub : ∀ y, S y → W y) :
    (count S : Int) * k ≤ over S (fun y => (into F W y : Int)) := by
  rw [← total_keep]
  apply total_le
  intro y
  by_cases sy : S y
  · have := lo y (sub y sy)
    simp [keep,sy,this]
  · simp [keep,sy]

theorem sumIntoPlus {k : Nat} (lo : ∀ y, W y → k ≤ into F W y) (S T : Set67)
    (sub : ∀ y, S y → W y) (small : ∀ y, T y → S y)
    (high : ∀ y, T y → k < into F W y) :
    (count S : Int) * k + (count T : Int) ≤ over S (fun y => (into F W y : Int)) := by
  rw [← total_keep, ← indicator, ← total_add]
  apply total_le
  intro y
  by_cases ty : T y
  · have := high y ty
    simp [keep,ty,small y ty]
    omega
  · by_cases sy : S y
    · have := lo y (sub y sy)
      simp [keep,ty,sy,this]
    · simp [keep,ty,sy]

theorem edgeAtLeast {k : Nat} (lo : ∀ y, W y → k ≤ into F W y) :
    (count W : Int) * k ≤ 2 * edges (cut F W) := by
  rw [← countIntoSum]
  exact sumIntoMin lo W fun _ h => h

private theorem cells (F : Host) (U W : Set67) :
    over U (fun y => (into F W y : Int)) =
    total fun y => total fun z => keep (U y ∧ W z ∧ F.adj y z) 1 := by
  unfold over into
  simp only [← indicator,take_out]
  refine total_congr fun y => total_congr fun z => ?_
  by_cases h : U y <;> simp [keep,h]
  split <;> split <;> simp_all

theorem swap (F : Host) (U W : Set67) :
    over U (fun y => (into F W y : Int)) = over W (fun y => (into F U y : Int)) := by
  rw [cells,cells,transpose]
  refine total_congr fun y => total_congr fun z => ?_
  have eq : (U z ∧ W y ∧ F.adj z y) = (W y ∧ U z ∧ F.adj y z) :=
    propext ⟨fun h => ⟨h.2.1,h.1,F.symm h.2.2⟩,fun h => ⟨h.2.1,h.1,F.symm h.2.2⟩⟩
  rw [eq]

theorem remoteEdges (tf : ∀ i j k, ¬ Tri F i j k) {x : V} (_hx : W x) :
    edges (cut F W) = edges (cut F (remote F W x)) +
      over (fun z => W z ∧ F.adj x z) (fun y => (into F W y : Int)) := by
  let R := remote F W x
  let N := fun z => W z ∧ F.adj x z
  have eq : over W (fun y => (into F W y : Int)) =
      over R (fun y => (into F R y : Int)) + over N (fun y => (into F W y : Int)) +
        over W (fun y => (into F N y : Int)) := by
    rw [cells,cells,cells,cells,← total_add,← total_add]
    apply total_congr
    intro i
    rw [← total_add,← total_add]
    apply total_congr
    intro j
    by_cases e : F.adj i j
    · by_cases hi : W i
      · by_cases hj : W j
        · by_cases ei : F.adj x i
          · have ej : ¬ F.adj x j := fun h => tf x i j ⟨ei,e,F.symm h⟩
            simp [keep,N,R,remote,hi,hj,ei,ej,e]
          · by_cases ej : F.adj x j
            · simp [keep,N,R,remote,hi,hj,ei,ej,e]
            · have ix : i ≠ x := fun h => ej (h ▸ e)
              have jx : j ≠ x := fun h => ei (h ▸ F.symm e)
              simp [keep,N,R,remote,hi,hj,ei,ej,e,ix,jx]
        · simp [keep,N,R,remote,hj]
      · simp [keep,N,R,remote,hi]
    · simp [keep,e]
  rw [countIntoSum,countIntoSum,swap F W N] at eq
  change _ = edges (cut F R) + over N _
  omega

/-- If the crude edge lower bound is tight, every degree-k vertex has only
degree-k neighbours. A vertex of larger degree would then force more
than two units of total excess and an all-k graph has none. -/
private theorem densityGain (tf : ∀ i j k, ¬ Tri F i j k) {k : Nat}
    (pos : 2 ≤ k) (nonempty : 0 < count W)
    (lo : ∀ y, W y → k ≤ into F W y) {m : Int}
    (lower : ∀ x, W x → into F W x = k →
      m ≤ edges (cut F (remote F W x)))
    (eq : (count W : Int) * k + 2 = 2 * (m + (k : Int)*k)) :
    m + (k : Int)*k + 1 ≤ edges (cut F W) := by
  apply Classical.byContradiction
  intro no
  have lowAdj (x y : V) (hx : W x) (hy : W y) (deg : into F W x = k) (e : F.adj x y) :
      into F W y ≤ k := by
    apply Nat.le_of_not_lt
    intro large
    have h := sumIntoPlus lo (fun z => W z ∧ F.adj x z) (fun z => z = y) (fun _ t => t.1)
      (fun _ t => t.symm ▸ (show W y ∧ F.adj x y from ⟨hy,e⟩)) (fun _ t => t.symm ▸ large)
    rw [count_singleton,show count (fun z => W z ∧ F.adj x z) = k from deg] at h
    have := lower x hx deg
    have := remoteEdges tf hx
    omega
  have reg (y : V) (hy : W y) : into F W y = k := by
    apply Nat.le_antisymm _ (lo y hy)
    apply Nat.le_of_not_lt
    intro high
    have h := sumIntoPlus lo W (fun z => W z ∧ F.adj y z) (fun _ t => t) (fun _ t => t.1)
      (fun z t => Nat.lt_of_le_of_ne (lo z t.1) fun eq =>
        Nat.not_lt_of_ge (lowAdj z y t.1 hy eq.symm (F.symm t.2)) high)
    rw [countIntoSum] at h
    change (count W : Int)*k + (into F W y : Int) ≤ _ at h
    omega
  have someW : ∃ x, W x := by
    apply Classical.byContradiction
    intro miss
    have := count_empty (S := W) fun x h => miss ⟨x,h⟩
    omega
  obtain ⟨x,hx⟩ := someW
  have h := sumIntoMin lo (fun z => W z ∧ F.adj x z) (fun _ t => t.1)
  rw [show count (fun z => W z ∧ F.adj x z) = k from reg x hx] at h
  have all : 2 * edges (cut F W) = (count W : Int)*k := by
    rw [← countIntoSum,← total_keep]
    apply total_congr
    intro y
    by_cases hy : W y
    · simp only [reg y hy]
    · simp [keep,hy]
  have := lower x hx (reg x hx)
  have := remoteEdges tf hx
  omega

theorem dense8 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 3)
    (n : count W = 8) : 10 ≤ edges (cut F W) := by
  apply densityGain (m := 5) (k := 2) tf (by decide) (by omega)
  · intro y hy
    have := degree3 tf bound hy
    omega
  · intro x hx d
    have r := remote_count F hx
    have h := edgeAtLeast (k := 2) (F := F) (W := remote F W x) (fun y hy => by
      have := degree2 tf (remote_bound bound hx) hy
      omega)
    omega
  · rw [n]
    decide

theorem dense12 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 4)
    (n : count W = 12) : 20 ≤ edges (cut F W) := by
  apply densityGain (m := 10) (k := 3) tf (by decide) (by omega)
  · intro y hy
    have := degree4 tf bound hy
    omega
  · intro x hx d
    have := remote_count F hx
    exact dense8 tf (remote_bound bound hx) (by omega)
  · rw [n]
    decide

theorem dense13 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 4)
    (n : count W = 13) : 26 ≤ edges (cut F W) := by
  have h := edgeAtLeast (k := 4) (F := F) (W := W) (fun y hy => by
    have := degree4 tf bound hy
    omega)
  omega

theorem deficit_eq (F : Host) (A W : Set67) :
    over W (fun y => 13 - (count A : Int) - (into F W y : Int)) =
      (count W : Int) * (13 - (count A : Int)) - 2 * edges (cut F W) := by
  rw [← countIntoSum, ← total_keep]
  unfold over
  rw [← total_sub]
  apply total_congr
  intro y
  by_cases hy : W y <;> simp [keep,hy]

variable {A : Set67} {D : V → Set67}

theorem deficit13 (f : Family F A W D) (a : count A = 9) (z : count W = 13) :
    over W (fun y => 13 - (count A : Int) - (into F W y : Int)) ≤ 0 := by
  have := dense13 f.tf (fun S s ind => by have := f.base S s ind; omega) z
  rw [deficit_eq,a,z]
  omega

theorem deficit12 (f : Family F A W D) (a : count A = 9) (z : count W = 12) :
    over W (fun y => 13 - (count A : Int) - (into F W y : Int)) ≤ 8 := by
  have := dense12 f.tf (fun S s ind => by have := f.base S s ind; omega) z
  rw [deficit_eq,a,z]
  omega

/-- A vertex of degree three would leave an independence-four base of
order thirteen. Its three neighbours then form a forbidden private group. -/
theorem minimum17 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 5)
    (n : count W = 17) {x : V} (hx : W x) : 4 ≤ into F W x := by
  have hi := degree5 tf bound hx
  apply Nat.le_of_not_lt
  intro low
  let P := remote F W x
  have np : count P = 13 := by
    have := remote_count F hx
    unfold P
    omega
  obtain ⟨B,_,b⟩ := select (P := W) (k := 9) (by omega)
  have someB : ∃ y, B y := by
    apply Classical.byContradiction
    intro none
    have := count_empty (S := B) fun y h => none ⟨y,h⟩
    omega
  obtain ⟨a,ba⟩ := someB
  let T := fun i y => i = a ∧ W y ∧ F.adj x y
  have fam : Family F B P T := by
    refine ⟨tf, fun _ _ _ h p => p.2.2 h.2.2,
      fun _ _ _ _ _ h k => h.1.trans k.1.symm,
      fun _ _ i j h k e => tf x i j ⟨h.2.2,e,F.symm k.2.2⟩,?_,?_⟩
    · intro i _
      apply Nat.le_trans _ hi.2
      exact count_mono fun _ h => h.2
    intro I _ S inc ind
    by_cases hit : I a
    · have sz := count_mono (S := fun i => i = a) (T := I) (fun _ e => e.symm ▸ hit)
      rw [count_singleton] at sz
      have := bound S (fun y sy => (inc y sy).elim (fun h => h.1) fun ⟨_,_,h⟩ => h.2.1) ind
      omega
    · have := remote_bound bound hx S
        (fun y sy => (inc y sy).resolve_right fun ⟨_,t,h⟩ => hit (h.1 ▸ t)) ind
      omega
  have eq : T a = (fun y => W y ∧ F.adj x y) :=
    funext fun _ => propext ⟨And.right,fun h => ⟨rfl,h⟩⟩
  have h := thirteenGroup fam b np a ba
  rw [eq] at h
  change into F W x ≤ 2 at h
  omega


namespace Seventeen

def four (F : Host) (W : Set67) : Set67 := fun x => W x ∧ into F W x = 4
def star (F : Host) (W : Set67) (x : V) : Set67 := fun y => W y ∧ F.adj x y

structure Base (F : Host) (W : Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  bound : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 5
  n : count W = 17

/-- Adjacent pairs here could be joined while preserving triangle-freeness. -/
def missing (F : Host) (W : Set67) : Host where
  adj x y := y ≠ x ∧ ¬ F.adj x y ∧ ∀ z, W z → F.adj x z → ¬ F.adj y z
  symm := fun h => ⟨Ne.symm h.1,fun e => h.2.1 (F.symm e),
    fun z hz a c => h.2.2 z hz c a⟩
  loopless := fun _ h => h.1 rfl

namespace Base

variable (b : Base F W) {x y : V}
include b

theorem totalFour :
    (count (four F W) : Int) + 2 * edges (cut F W) = 85 := by
  have eq : (count (four F W) : Int) + over W (fun z => (into F W z : Int)) =
      (count W : Int) * 5 := by
    unfold over
    rw [← indicator,← total_add,← total_keep]
    apply total_congr
    intro z
    by_cases hz : W z
    · have := degree_top b.tf b.bound z
      have := minimum17 b.tf b.bound b.n hz
      simp [keep,hz,four]
      split <;> omega
    · simp [keep,hz,four]
  rw [countIntoSum,b.n] at eq
  omega

theorem localFour (hx : four F W x) :
    edges (cut F (remote F W x)) + 20 =
      edges (cut F W) + (into F (four F W) x : Int) := by
  have s : over (star F W x) (fun z => (into F W z : Int)) + (into F (four F W) x : Int) =
      (count (star F W x) : Int) * 5 := by
    unfold over into
    rw [← indicator,← total_add,← total_keep]
    apply total_congr
    intro z
    by_cases hz : W z
    · have := degree_top b.tf b.bound z
      have := minimum17 b.tf b.bound b.n hz
      unfold into at *
      by_cases e : F.adj x z <;> simp [star,keep,hz,e,four,into]
      split <;> omega
    · simp [star,keep,hz,four]
  rw [show count (star F W x) = 4 from hx.2] at s
  have e := remoteEdges b.tf hx.1
  change _ = _ + over (star F W x) _ at e
  omega

theorem rangeFour (hx : four F W x) :
    40 - edges (cut F W) ≤ (into F (four F W) x : Int) := by
  have k := remote_count F hx.1
  rw [b.n,hx.2] at k
  have := dense12 b.tf (remote_bound b.bound hx.1) (by omega)
  have := b.localFour hx
  omega

theorem single (hx : four F W x) (hy : remote F W x y) :
    into F (star F W x) y + 3 ≤ into F W y := by
  have h : into F (star F W x) y + into F (remote F W x) y ≤ into F W y :=
    count_disjoint_le (fun _ e => ⟨e.1.1,e.2⟩) (fun _ e => ⟨e.1.1,e.2⟩)
      (fun _ h k => k.1.2.2 h.1.2)
  have k := remote_count F hx.1
  rw [b.n,hx.2] at k
  have := degree4 b.tf (remote_bound b.bound hx.1) hy
  omega

/-- At most two vertices missed by x's star except for their contact at y
can be neighbours of y. They join the other three spokes safely in F. -/
theorem privatePair (hx : four F W x) (hy : star F W x y) (T : Set67)
    (miss : ∀ z, T z → remote F W x z) (contact : ∀ z, T z → F.adj z y)
    (oneHit : ∀ z, T z → into F (star F W x) z ≤ 1) :
    count T ≤ 2 := by
  let S := fun z => star F W x z ∧ z ≠ y
  have len := count_cover_le (U := star F W x) (S := S) (T := fun z => z = y)
    (fun z h => (Classical.em (z = y)).symm.imp_left fun e => ⟨h,e⟩)
  rw [count_singleton,show count (star F W x) = 4 from hx.2] at len
  let U := fun z => S z ∨ T z
  have sep (i j : V) (hi : S i) (hj : T j) (e : F.adj j i) : False :=
    hi.2 (one (A := fun z => star F W x z ∧ F.adj j z) (oneHit j hj)
      ⟨hi.1,e⟩ ⟨hy,contact j hj⟩)
  have ind : Independent F U := by
    rintro i j (a|a) (c|c) e
    · exact b.tf x i j ⟨a.1.2,e,F.symm c.1.2⟩
    · exact sep i j a c (F.symm e)
    · exact sep j i c a e
    · exact b.tf y i j ⟨F.symm (contact i a),e,contact j c⟩
  have low := count_disjoint_le (U := U) (S := S) (T := T)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun z a c => (miss z c).2.2 a.1.2)
  have high := b.bound U
    (fun z h => h.elim (fun a => a.1.1) (fun t => (miss z t).1)) ind
  omega

theorem fourNeighbours (y : V) (hy : W y) : into F (four F W) y ≤ 3 := by
  let R := fun z => four F W z ∧ F.adj y z
  by_cases e : ∃ x, R x
  · obtain ⟨x,hx⟩ := e
    let T := fun z => R z ∧ z ≠ x
    have miss (z) (h : T z) : remote F W x z :=
      ⟨h.1.1.1,h.2,fun e => b.tf y x z ⟨hx.2,e,F.symm h.1.2⟩⟩
    have p := b.privatePair hx.1 ⟨hy,F.symm hx.2⟩ T miss
      (fun _ h => F.symm h.1.2) (fun z h => by
        have := b.single hx.1 (miss z h)
        rw [h.1.1.2] at this
        omega)
    have c := count_cover_le (U := R) (S := T) (T := fun z => z = x)
      (fun z h => (Classical.em (z = x)).symm.imp_left fun n => ⟨h,n⟩)
    rw [count_singleton] at c
    change count R ≤ 3
    omega
  · change count R ≤ 3
    rw [count_empty (fun z h => e ⟨z,h⟩)]
    decide

theorem dense : 38 ≤ edges (cut F W) := by
  apply Int.le_of_not_gt
  intro few
  have t := b.totalFour
  have eq : over (four F W) (fun z => (into F (four F W) z : Int)) =
      (count (four F W) : Int) * 3 := by
    rw [← total_keep]
    apply total_congr
    intro z
    by_cases h : four F W z
    · have := b.rangeFour h
      have := b.fourNeighbours z h.1
      simp [keep,h]
      omega
    · simp [keep,h]
  rw [countIntoSum] at eq
  omega

theorem missingFour (hx : four F W x) (hy : W y) (m : (missing F W).adj x y) :
    four F W y := by
  have lim := degree_top b.tf (remote_bound b.bound hx.1) y
  have sub : into F W y ≤ into F (remote F W x) y :=
    count_mono fun z h => ⟨⟨h.1,fun eq => m.2.1 (F.symm (eq ▸ h.2)),
      fun a => m.2.2 z h.1 a h.2⟩,h.2⟩
  have := minimum17 b.tf b.bound b.n hy
  exact ⟨hy,by omega⟩

theorem hasMissing (few : edges (cut F W) ≤ 39) (hx : four F W x) :
    1 ≤ into (missing F W) (four F W) x := by
  classical
  apply Nat.le_of_not_gt
  intro no
  let N := star F W x
  let R := remote F W x
  have nc : count N = 4 := hx.2
  have rc : count R = 12 := by
    have h := remote_count F hx.1
    rw [b.n,hx.2] at h
    unfold R
    omega
  have hit (z) (hz : R z) : ∃ y, N y ∧ F.adj z y := by
    apply Classical.byContradiction
    intro none
    have m : (missing F W).adj x z :=
      ⟨hz.2.1,hz.2.2,fun i wi xi zi => none ⟨i,⟨wi,xi⟩,zi⟩⟩
    have l : count (fun y => y = z) ≤ into (missing F W) (four F W) x :=
      count_mono fun _ eq => eq.symm ▸
        (show four F W z ∧ (missing F W).adj x z from ⟨b.missingFour hx hz.1 m,m⟩)
    rw [count_singleton] at l
    omega
  let T := fun z => R z ∧ into F N z ≤ 1
  let l := (List.finRange 67).filter fun y => decide (N y)
  have len : l.length = 4 := nc
  have le := count_covered (S := T) l (fun y z => T z ∧ F.adj z y) 2
    (by
      intro z h
      obtain ⟨y,ny,zy⟩ := hit z h.1
      exact ⟨y,by simp [l,ny],h,zy⟩)
    (fun y hy => b.privatePair hx (show N y from by simpa [l] using hy) _
      (fun _ h => h.1.1) (fun _ h => h.2) (fun _ h => h.1.2))
  rw [len] at le
  have charge : (count R : Int) * 2 + (count (fun y => y = x) : Int) * 4 ≤
      over W (fun y => (into F N y : Int)) + count T := by
    rw [← total_keep,← total_keep,← indicator]
    unfold over
    rw [← total_add,← total_add]
    apply total_le
    intro y
    by_cases r : R y
    · obtain ⟨z,nz,yz⟩ := hit y r
      have low : count (fun i => i = z) ≤ into F N y :=
        count_mono fun _ eq => eq.symm ▸ (show N z ∧ F.adj y z from ⟨nz,yz⟩)
      rw [count_singleton] at low
      have ne := r.2.1
      simp [keep,T,r,r.1,ne]
      split <;> omega
    by_cases eq : y = x
    · subst y
      have id : (fun z => N z ∧ F.adj x z) = N :=
        funext fun _ => propext ⟨And.left,fun h => ⟨h,h.2⟩⟩
      simp [keep,T,r,hx.1,into,id,nc]
    · simp [keep,T,r,eq]
      split <;> omega
  rw [count_singleton,rc,swap] at charge
  have e := remoteEdges b.tf hx.1
  change _ = edges (cut F R) + over N _ at e
  have u := dense12 b.tf (remote_bound b.bound hx.1) rc
  change 20 ≤ edges (cut F R) at u
  omega

theorem twoMissing (few : edges (cut F W) ≤ 39) :
    ∃ x, four F W x ∧ 2 ≤ into (missing F W) (four F W) x := by
  apply Classical.byContradiction
  intro no
  have eq : over (four F W) (fun z => (into (missing F W) (four F W) z : Int)) =
      (count (four F W) : Int) := by
    rw [← indicator]
    apply total_congr
    intro z
    by_cases hz : four F W z
    · have lt : ¬ 2 ≤ into (missing F W) (four F W) z := fun h => no ⟨z,hz,h⟩
      have := b.hasMissing few hz
      simp [keep,hz]
      omega
    · simp [keep,hz]
  rw [countIntoSum] at eq
  have := b.totalFour
  omega

theorem missedPair {p q : V} (hx : four F W x)
    (hp : four F W p) (hq : four F W q)
    (mp : (missing F W).adj x p) (mq : (missing F W).adj x q)
    (ne : p ≠ q) : F.adj p q := by
  apply Classical.byContradiction
  intro no
  let S := fun z => z = p ∨ z = q
  let U := fun z => star F W x z ∨ S z
  have s : 2 ≤ count S := by
    have h := count_disjoint_le (U := S) (S := fun i => i = p) (T := fun i => i = q)
      (fun _ e => .inl e) (fun _ e => .inr e) (fun _ e f => ne (e.symm.trans f))
    rw [count_singleton,count_singleton] at h
    exact h
  have small := count_disjoint_le (U := U) (S := star F W x) (T := S)
    (fun _ h => .inl h) (fun _ h => .inr h)
    (fun _ h k => k.elim (fun e => mp.2.1 (e ▸ h.2)) (fun e => mq.2.1 (e ▸ h.2)))
  rw [show count (star F W x) = 4 from hx.2] at small
  have lim := b.bound U (fun _ h => h.elim And.left
    (fun k => k.elim (fun e => e.symm ▸ hp.1) (fun e => e.symm ▸ hq.1))) (by
    rintro i j (a|rfl|rfl) (c|rfl|rfl) e
    · exact b.tf x i j ⟨a.2,e,F.symm c.2⟩
    · exact mp.2.2 i a.1 a.2 (F.symm e)
    · exact mq.2.2 i a.1 a.2 (F.symm e)
    · exact mp.2.2 j c.1 c.2 e
    · exact F.loopless _ e
    · exact no e
    · exact mq.2.2 j c.1 c.2 e
    · exact no (F.symm e)
    · exact F.loopless _ e)
  omega

theorem masksWidth (hx : four F W x) (hy : star F W x y) :
    into F (remote F W x) y + 1 = into F W y := by
  have lo := count_disjoint_le (U := star F W y) (S := star F (remote F W x) y)
    (T := fun z => z = x) (fun _ h => ⟨h.1.1,h.2⟩)
    (fun _ e => e.symm ▸ (show star F W y x from ⟨hx.1,F.symm hy.2⟩))
    (fun _ h => h.1.2.1)
  have hi := count_cover_le (U := star F W y) (S := star F (remote F W x) y)
    (T := fun z => z = x) (fun z hz => (Classical.em (z = x)).symm.imp_left fun ne =>
      ⟨⟨hz.1,ne,fun e => b.tf x y z ⟨hy.2,hz.2,F.symm e⟩⟩,hz.2⟩)
  rw [count_singleton] at lo hi
  exact Nat.le_antisymm lo hi

/-- A low row shares at most one position with a high row, and none
with another low row. The common root was already counted. -/
theorem overlap {u v : V} (hx : four F W x)
    (hu : four F W u) (xu : F.adj x u) (hv : star F W x v) (ne : v ≠ u) :
    count (fun z => remote F W x z ∧ F.adj u z ∧ F.adj v z) + 4 ≤ into F W v := by
  have k := b.single hu (y := v) ⟨hv.1,ne,fun e => b.tf x u v ⟨xu,e,F.symm hv.2⟩⟩
  have h := count_disjoint_le (U := star F (star F W u) v)
    (S := fun z => remote F W x z ∧ F.adj u z ∧ F.adj v z)
    (T := fun z => z = x) (fun _ t => ⟨⟨t.1.1,t.2.1⟩,t.2.2⟩)
    (fun _ e => e.symm ▸ (show star F (star F W u) v x from ⟨⟨hx.1,F.symm xu⟩,F.symm hv.2⟩))
    (fun _ t => t.1.2.1)
  rw [count_singleton] at h
  change _ ≤ into F (star F W u) v at h
  omega

theorem sparseStar {p q : V} (hx : four F W x)
    (hp : four F W p) (hq : four F W q)
    (mp : (missing F W).adj x p) (mq : (missing F W).adj x q)
    (ne : p ≠ q) : into F (four F W) x ≤ 2 := by
  classical
  apply Nat.le_of_not_lt
  intro many
  let R := remote F W x
  let N := star F W x
  let L := star F (four F W) x
  have nc : count N = 4 := hx.2
  have lc : 3 ≤ count L := many
  have sn (u) (hu : L u) : N u := ⟨hu.1.1,hu.2⟩
  have high : ∃ v, N v ∧ into F W v = 5 := by
    apply Classical.byContradiction
    intro no
    have h : count N ≤ into F (four F W) x := count_mono fun u a => by
      have := degree_top b.tf b.bound u
      have := minimum17 b.tf b.bound b.n a.1
      have : into F W u ≠ 5 := fun e => no ⟨u,a,e⟩
      exact ⟨⟨a.1,by omega⟩,a.2⟩
    have := b.fourNeighbours x hx.1
    omega
  obtain ⟨v,nv,dv⟩ := high
  have vl : ¬ L v := fun h => by have := h.1.2; omega
  have cover (u) (nu : N u) (dif : u ≠ v) : L u := by
    apply Classical.byContradiction
    intro no
    let T := fun i => L i ∨ i = v
    have a := count_lt (S := L) (T := T) (fun _ h => .inl h) (v := v) (.inr rfl) vl
    have c := count_lt (S := T) (T := N)
      (fun i h => h.elim (sn i) (fun e => e.symm ▸ nv)) nu (fun h => h.elim no dif)
    omega
  have rp : R p := ⟨hp.1,mp.1,mp.2.1⟩
  let T := fun u z => R z ∧ F.adj u z ∧ ¬ F.adj v z
  have unique (u z) (lu : L u) (t : T u z) (w) (nw : N w) (wz : F.adj w z) : w = u := by
    apply Classical.byContradiction
    intro dif
    have lw := cover w nw (fun e => t.2.2 (e ▸ wz))
    have a := b.overlap hx lu.1 lu.2 nw dif
    have h := count_mono (S := fun i => i = z) (T := fun i => R i ∧ F.adj u i ∧ F.adj w i)
      (fun _ e => e.symm ▸ (show R z ∧ F.adj u z ∧ F.adj w z from ⟨t.1,t.2.1,wz⟩))
    rw [count_singleton] at h
    unfold R at h
    rw [lw.1.2] at a
    omega
  have hit (u) (lu : L u) : ∃ z, T u z ∧ F.adj p z := by
    have wide : 2 ≤ count (T u) := by
      have a := b.overlap hx lu.1 lu.2 nv (fun e => vl (e.symm ▸ lu))
      have h := count_cover_le (U := star F R u) (S := fun z => R z ∧ F.adj u z ∧ F.adj v z)
        (T := T u) (fun z h => (Classical.em (F.adj v z)).imp
          (fun e => ⟨h.1,h.2,e⟩) (fun e => ⟨h.1,h.2,e⟩))
      have k := b.masksWidth hx (sn u lu)
      rw [lu.1.2] at k
      change count (star F R u) + 1 = 4 at k
      unfold R at *
      omega
    apply Classical.byContradiction
    intro no
    let B := fun z => N z ∧ z ≠ u
    let C := fun z => B z ∨ T u z
    have h := count_cover_le (U := N) (S := B) (T := fun z => z = u)
      (fun z nz => (Classical.em (z = u)).symm.imp_left fun e => ⟨nz,e⟩)
    rw [count_singleton] at h
    have l := count_disjoint_le (U := C) (S := B) (T := T u)
      (fun _ t => .inl t) (fun _ t => .inr t) (fun _ t a => a.1.2.2 t.1.2)
    have remoteP (z) (c : C z) : remote F W p z := by
      rcases c with a|t
      · exact ⟨a.1.1,fun e => mp.2.1 (e ▸ a.1.2),mp.2.2 z a.1.1 a.1.2⟩
      · exact ⟨t.1.1,fun e => mp.2.2 u lu.1.1 lu.2 (F.symm (e ▸ t.2.1)),
          fun e => no ⟨z,t,e⟩⟩
    have up := remote_bound b.bound hp.1 C remoteP (by
      rintro i j (a|a) (c|c) e
      · exact b.tf x i j ⟨a.1.2,e,F.symm c.1.2⟩
      · exact a.2 (unique u j lu c i a.1 e)
      · exact c.2 (unique u i lu a j c.1 (F.symm e))
      · exact b.tf u i j ⟨a.2.1,e,F.symm c.2.1⟩)
    omega
  let P := fun z => R z ∧ F.adj p z ∧ ¬ F.adj v z ∧ z ≠ q
  let l := (List.finRange 67).filter fun z => @decide (P z) (Classical.propDecidable _)
  have low := count_covered (S := L) l (fun z i => L i ∧ T i z) 1 (by
    intro u lu
    obtain ⟨z,t,e⟩ := hit u lu
    have pz : P z := ⟨t.1,e,t.2.2,fun eq => mq.2.2 u lu.1.1 lu.2 (F.symm (eq ▸ t.2.1))⟩
    exact ⟨z,by simp [l,pz],lu,t⟩) (by
      intro z _
      by_cases e : ∃ i, L i ∧ T i z
      · obtain ⟨i,li,ti⟩ := e
        rw [← count_singleton i]
        exact count_mono fun j h => unique i z li ti j (sn j h.1) h.2.2.1
      · rw [count_empty (fun i t => e ⟨i,t⟩)]
        decide)
  rw [Nat.one_mul] at low
  change count L ≤ count P at low
  have meet : ∃ z, R z ∧ F.adj v z ∧ F.adj p z := by
    apply Classical.byContradiction
    intro no
    have h := b.masksWidth hx nv
    rw [dv] at h
    have a := degree_top b.tf (remote_bound (remote_bound b.bound hx.1) rp) v
    have sub : into F R v ≤ into F (remote F R p) v :=
      count_mono fun z hz => ⟨⟨hz.1,fun e => mp.2.2 v nv.1 nv.2 (F.symm (e ▸ hz.2)),
        fun e => no ⟨z,hz.1,hz.2,e⟩⟩,hz.2⟩
    change into F R v + 1 = 5 at h
    change into F (remote F R p) v ≤ 3 at a
    omega
  obtain ⟨z,rz,vz,pz⟩ := meet
  let C := fun i => P i ∨ i = q
  have c := count_lt (S := P) (T := C) (fun _ e => .inl e) (v := q)
    (.inr rfl) (fun h => h.2.2.2 rfl)
  have pq := b.missedPair hx hp hq mp mq ne
  have up := count_lt (S := C) (T := star F W p)
    (fun i h => h.elim (fun a => ⟨a.1.1,a.2.1⟩)
      (fun e => e.symm ▸ (show star F W p q from ⟨hq.1,pq⟩))) (v := z) ⟨rz.1,pz⟩
    (fun h => h.elim (fun t => t.2.2.1 vz)
      (fun e => mq.2.2 v nv.1 nv.2 (F.symm (e ▸ vz))))
  rw [show count (star F W p) = 4 from hp.2] at up
  omega

end Base
/-- A test on a twelve-vertex triangle-free base R with four independent
masks indexed by N. Edges outside R enter only through those four masks.
Here s counts masks of size three. -/
structure Masks (F : Host) (R N : Set67) : Prop where
  baseSize : count R = 12
  masks : count N = 4
  tf : ∀ i j k, ¬ Tri F i j k
  alpha : ∀ S : Set67, (∀ y, S y → R y) → Independent F S → count S ≤ 4
  width : ∀ i, N i → 3 ≤ into F R i ∧ into F R i ≤ 4
  sizes : (edges (cut F R), count (fun i => N i ∧ into F R i = 3)) ∈
    [((20 : Int),1), (20,2), (21,2)]
  column : ∀ y, R y → 4 ≤ into F R y + into F N y ∧ into F R y + into F N y ≤ 5
  missed : ∃ p q, R p ∧ R q ∧ F.adj p q ∧ into F N p = 0 ∧ into F N q = 0
  touch : ∀ S : Set67, (∀ y, S y → R y) → Independent F S →
    count S ≤ 1 + count (fun i => N i ∧ ∃ z, S z ∧ F.adj i z)

def NoMasks : Prop := ∀ {F R N}, Masks F R N → False

theorem Base.extract (b : Base F W) (few : edges (cut F W) ≤ 39) :
    ∃ R N, Masks F R N := by
  obtain ⟨x,hx,large⟩ := b.twoMissing few
  let M := star (missing F W) (four F W) x
  have pair : ∃ p q, M p ∧ M q ∧ p ≠ q := by
    apply Classical.byContradiction
    intro no
    change 2 ≤ count M at large
    by_cases e : ∃ p, M p
    · obtain ⟨p,hp⟩ := e
      have m := count_mono (S := M) (T := fun q => q = p)
        (fun q hq => Classical.byContradiction fun ne => no ⟨q,p,hq,hp,ne⟩)
      rw [count_singleton] at m
      omega
    · rw [count_empty (fun i h => e ⟨i,h⟩)] at large
      omega
  obtain ⟨p,q,hp,hq,ne⟩ := pair
  let R := remote F W x
  let N := star F W x
  have rc : count R = 12 := by
    have h := remote_count F hx.1
    rw [b.n,hx.2] at h
    unfold R
    omega
  have nc : count N = 4 := hx.2
  have off (y) (hy : M y) : into F N y = 0 :=
    count_empty fun z hz => hy.2.2.2 z hz.1.1 hz.1.2 hz.2
  have width (i) (ni : N i) : into F R i + 1 = into F W i := b.masksWidth hx ni
  refine ⟨R,N,rc,nc,b.tf,remote_bound b.bound hx.1,?_,?_,?_,
    ⟨p,q,⟨hp.1.1,hp.2.1,hp.2.2.1⟩,⟨hq.1.1,hq.2.1,hq.2.2.1⟩,
      b.missedPair hx hp.1 hq.1 hp.2 hq.2 ne,off p hp,off q hq⟩,?_⟩
  · intro i ni
    have := width i ni
    have := minimum17 b.tf b.bound b.n ni.1
    have := degree_top b.tf b.bound i
    omega
  · have eq : (fun i => N i ∧ into F R i = 3) = star F (four F W) x := by
      funext i
      apply propext
      constructor
      · intro a
        have := width i a.1
        exact ⟨⟨a.1.1,by omega⟩,a.1.2⟩
      · intro h
        have v : N i := ⟨h.1.1,h.2⟩
        have := width i v
        have := h.1.2
        exact ⟨v,by omega⟩
    rw [eq,show count (star F (four F W) x) = into F (four F W) x from rfl]
    have := b.rangeFour hx
    have := b.localFour hx
    have := b.dense
    have := b.sparseStar hx hp.1 hq.1 hp.2 hq.2 ne
    unfold R
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  · intro y h
    have l : into F R y + into F N y ≤ into F W y :=
      count_disjoint_le (fun _ e => ⟨e.1.1,e.2⟩) (fun _ e => ⟨e.1.1,e.2⟩)
        (fun _ e a => e.1.2.2 a.1.2)
    have u : into F W y ≤ into F R y + into F N y := by
      apply count_cover_le
      intro z hz
      by_cases e : F.adj x z
      · exact .inr ⟨⟨hz.1,e⟩,hz.2⟩
      · exact .inl ⟨⟨hz.1,fun eq => h.2.2 (F.symm (eq ▸ hz.2)),e⟩,hz.2⟩
    have := minimum17 b.tf b.bound b.n h.1
    have := degree_top b.tf b.bound y
    omega
  · intro S sub ind
    let I := fun i => N i ∧ ∃ z, S z ∧ F.adj i z
    let T := fun i => N i ∧ ¬ I i
    let U := fun i => S i ∨ T i
    have c := count_cover_le (U := N) (S := T) (T := I)
      (fun i h => (Classical.em (I i)).symm.imp_left fun n => ⟨h,n⟩)
    have d := count_disjoint_le (U := U) (S := S) (T := T)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun i h k => (sub i h).2.2 k.1.2)
    have u := b.bound U (fun i h => h.elim (fun s => (sub i s).1) (fun t => t.1.1)) (by
      rintro i j (a|a) (h|h) e
      · exact ind i j a h e
      · exact h.2 ⟨h.1,i,a,F.symm e⟩
      · exact a.2 ⟨a.1,j,h,e⟩
      · exact b.tf x i j ⟨a.1.2,e,F.symm h.1.2⟩)
    change count S ≤ 1 + count I
    omega

theorem Base.sharp (b : Base F W) (tests : NoMasks) : 40 ≤ edges (cut F W) := by
  apply Int.le_of_not_gt
  intro h
  obtain ⟨_,_,m⟩ := b.extract (by omega)
  exact tests m

end Seventeen
end Erdos151.Order67.Private41
