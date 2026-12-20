import order67_lean.private41.Eighteen
import order67_lean.private41.Density
import order67_lean.private41.Eleven
import order67_lean.private41.Shapes
import order67_lean.private41.Triple

/-! Ten-anchor rows by charging and exchange in the given family. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41
open scoped Classical

variable {F : Host} {A W : Set67} {D : V → Set67}

private theorem tenAlpha (f : Family F A W D) (a : count A = 10) :
    ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 3 := by
  intro S sub ind
  have := f.base S sub ind
  omega

/-- At eight positions there are at most four charges to spend.
A four alone uses at least four, a triple at least one. -/
theorem ten8Cost (f : Family F A W D) (a : count A = 10) (z : count W = 8) :
    over A (fun x => cost F W (D x)) ≤ 4 := by
  have h := charges f
  rw [deficit_eq,a,z] at h
  have := dense8 f.tf (tenAlpha f a) z
  omega

theorem excludeTen8 : Excludes 10 8 3 [(2,2),(1,2),(0,5)] := by
  intro F A W D f a z b n mem shape
  obtain ⟨I,J,ij,ja,bi,nj,quads,triples,_⟩ := shape
  have low : (count I : Int) * 3 + (count J : Int) ≤ over A (fun x => cost F W (D x)) := by
    rw [← total_keep,← indicator,← total_add]
    unfold over
    apply total_le
    intro x
    by_cases i : I x
    · have := quads x i
      have := saturatedCost f (ja x (ij x i)) (by omega)
      simp only [keep,if_pos i,if_pos (ij x i),if_pos (ja x (ij x i))]
      omega
    by_cases j : J x
    · have := tripleCost f a z x (ja x j) (triples x j i)
      simp [keep,i,j,ja x j,this]
    · have := cost_nonneg F W (D x)
      simp only [keep,if_neg i,if_neg j]
      split <;> omega
  have hi := ten8Cost f a z
  simp at mem
  omega

namespace Quad

variable {S T B : Set67} {x y u v : V}

private theorem coverEdges (H : Host) (P : V → V → Set67)
    (hit : ∀ y, T y → ∃ i j, H.adj i j ∧ P i j y)
    (flip : ∀ i j y, P i j y → P j i y)
    (uniq : ∀ i j, H.adj i j → count (P i j) ≤ 1) :
    (count T : Int) ≤ edges H := by
  let row := fun i => ((List.finRange 67).filter fun j =>
    decide (H.adj i j ∧ i < j)).map fun j => (i,j)
  let L := (List.finRange 67).flatMap row
  have mem (i j) : (i,j) ∈ L ↔ H.adj i j ∧ i < j := by simp [L,row]
  have len : (L.length : Int) = edges H := by
    unfold L edges pairs
    rw [List.length_flatMap]
    simp [row,count]
  have c := count_covered (S := T) L (fun p => P p.1 p.2) 1
    (by
      intro y hy
      obtain ⟨i,j,e,h⟩ := hit y hy
      by_cases lt : i < j
      · exact ⟨(i,j),(mem _ _).mpr ⟨e,lt⟩,h⟩
      · have ne : i ≠ j := fun eq => H.loopless j (eq ▸ e)
        exact ⟨(j,i),(mem _ _).mpr ⟨H.symm e,Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun h => ne (Fin.ext h.symm))⟩,flip i j y h⟩)
    (by rintro ⟨i,j⟩ h; exact uniq i j ((mem i j).mp h).1)
  rw [Nat.one_mul] at c
  omega

/-- Three independent vertices cannot collectively meet only two
members of a full group. -/
private theorem three (f : Family F A W D) (ax : A x)
    (full : count A + count (D x) = 14)
    (hy : W y) (hu : W u) (hv : W v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v)
    (nyu : ¬ F.adj y u) (nyv : ¬ F.adj y v)
    (size : into F (D x) y = 2)
    (partU : ∀ i, D x i → F.adj u i → F.adj y i)
    (partV : ∀ i, D x i → F.adj v i → F.adj y i) : F.adj u v := by
  apply Classical.byContradiction
  intro missed
  let pair := fun i => i = u ∨ i = v
  let R := fun i => i = y ∨ pair i
  have ind : Independent F R := by
    rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl)
    · exact F.loopless _
    · exact nyu
    · exact nyv
    · exact fun e => nyu (F.symm e)
    · exact F.loopless _
    · exact missed
    · exact fun e => nyv (F.symm e)
    · exact fun e => missed (F.symm e)
    · exact F.loopless _
  have s : count R ≤ into F (D x) y := by
    apply saturatedExchange f ax full _ ind
    · rintro i a (rfl|rfl|rfl) h e
      · exact ⟨h,e⟩
      · exact ⟨h,partU a h e⟩
      · exact ⟨h,partV a h e⟩
    · rintro i (rfl|rfl|rfl) <;> assumption
  have low := count_disjoint_le (U := pair) (S := fun i => i = u) (T := fun i => i = v)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ a b => uv (a.symm.trans b))
  have high := count_lt (S := pair) (T := R) (fun _ h => .inr h)
    (v := y) (.inl rfl) (fun h => h.elim yu yv)
  rw [count_singleton,count_singleton] at low
  omega

private theorem twoVertices (size : count B = 2) :
    ∃ u v, B u ∧ B v ∧ u ≠ v ∧ ∀ i, B i → i = u ∨ i = v := by
  have pair : ∃ u v, B u ∧ B v ∧ u ≠ v := by
    apply Classical.byContradiction
    intro no
    by_cases existsB : ∃ i, B i
    · obtain ⟨i,hi⟩ := existsB
      have m := count_mono (S := B) (T := fun x => x = i)
        (fun j hj => Classical.byContradiction fun n => no ⟨j,i,hj,hi,n⟩)
      rw [count_singleton] at m
      omega
    · have := count_empty (S := B) fun i hi => existsB ⟨i,hi⟩
      omega
  obtain ⟨p,q,hp,hq,ne⟩ := pair
  refine ⟨p,q,hp,hq,ne,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro no
  let E := fun j => j = p ∨ j = q
  have low := count_disjoint_le (U := E) (S := fun j => j = p) (T := fun j => j = q)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun _ a b => ne (a.symm.trans b))
  have high := count_lt (S := E) (T := B)
    (fun _ h => h.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)) hi no
  rw [count_singleton,count_singleton] at low
  omega

open Eighteen

/-- At equality every member of the full group is hit by a unique
vertex of S, the set of single hits. -/
private theorem bijective (f : Family F A W D) (ax : A x)
    (full : count A + count (D x) = 14)
    (small : ∀ i, S i → W i ∧ into F (D x) i ≤ 1)
    (same : count S = count (D x)) (u : V) (du : D x u) :
    ∃ i, S i ∧ F.adj i u := by
  have onehit (i : V) (si : S i) : 1 ≤ into F (D x) i := by
    have lo := saturatedExchange f ax full (S := fun y => y = i)
      (R := fun y => D x y ∧ F.adj i y) (fun _ e => e.symm ▸ (small i si).1)
      (by rintro _ _ rfl rfl; exact F.loopless _) (fun _ _ e d h => ⟨d,e ▸ h⟩)
    rwa [count_singleton] at lo
  have only (a : V) (da : D x a) : (into F S a : Int) ≤ 1 := by
    have lo := saturatedExchange f ax full (S := fun i => S i ∧ F.adj a i)
      (R := fun i => i = a) (fun i h => (small i h.1).1)
      (fun i j hi hj e => f.tf a i j ⟨hi.2,e,F.symm hj.2⟩)
      (fun i _ h dz e => one (A := fun y => D x y ∧ F.adj i y)
        (small i h.1).2 ⟨dz,e⟩ ⟨da,F.symm h.2⟩)
    rw [count_singleton] at lo
    exact Int.ofNat_le.mpr lo
  have eq : over (D x) (fun _ => 1) ≤ over (D x) (fun a => (into F S a : Int)) := by
    rw [swap, constSum (k := 1) (fun _ _ => rfl), ← same]
    rw [constSum (k := 1) (fun i hi => show (into F (D x) i : Int) = 1 from by
      have := onehit i hi
      have := (small i hi).2
      omega)]
    exact Int.le_refl _
  have t := tight only eq u du
  obtain ⟨i,hi,e⟩ := pick (S := fun i => S i ∧ F.adj u i) (show 0 < into F S u by omega)
  exact ⟨i,hi,F.symm e⟩

/-- The two hits of a double correspond to adjacent single hits.
Two doubles cannot represent the same edge, by the same exchange. -/
theorem distinctEdges (f : Family F A W D) (ax : A x)
    (full : count A + count (D x) = 14)
    (small : ∀ i, S i → W i ∧ into F (D x) i ≤ 1)
    (same : count S = count (D x))
    (large : ∀ i, T i → W i ∧ into F (D x) i = 2) :
    (count T : Int) ≤ edges (cut F S) := by
  let link := fun i y => ∃ a, D x a ∧ F.adj i a ∧ F.adj y a
  let P := fun i j y => T y ∧ link i y ∧ link j y
  have different (i y) (si : S i) (ty : T y) : y ≠ i := by
    intro eq
    subst y
    have := (small i si).2
    have := (large i ty).2
    omega
  have no (i y) (h : link i y) : ¬ F.adj y i := by
    obtain ⟨a,_,ia,ya⟩ := h
    exact fun e => f.tf y i a ⟨e,ia,F.symm ya⟩
  have sub (i y) (si : S i) (h : link i y) (a) (da : D x a) (ia : F.adj i a) : F.adj y a := by
    obtain ⟨b,db,ib,yb⟩ := h
    have eq := one (A := fun z => D x z ∧ F.adj i z) (small i si).2 ⟨db,ib⟩ ⟨da,ia⟩
    exact eq ▸ yb
  apply coverEdges (cut F S) P
  · intro y ty
    obtain ⟨a,b,⟨da,ya⟩,⟨db,yb⟩,ab,_⟩ :=
      twoVertices (B := fun z => D x z ∧ F.adj y z) (large y ty).2
    obtain ⟨i,si,ia⟩ := bijective f ax full small same a da
    obtain ⟨j,sj,jb⟩ := bijective f ax full small same b db
    have ne : i ≠ j := by
      intro eq
      subst j
      exact ab (one (A := fun z => D x z ∧ F.adj i z) (small i si).2 ⟨da,ia⟩ ⟨db,jb⟩)
    have iy : link i y := ⟨a,da,ia,ya⟩
    have jy : link j y := ⟨b,db,jb,yb⟩
    have e := three f ax full (large y ty).1 (small i si).1 (small j sj).1
      (different i y si ty) (different j y sj ty) ne (no i y iy) (no j y jy) (large y ty).2
      (sub i y si iy) (sub j y sj jy)
    exact ⟨i,j,⟨e,si,sj⟩,ty,iy,jy⟩
  · exact fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩
  · rintro i j ⟨ij,si,sj⟩
    by_cases existsP : ∃ t, P i j t
    · obtain ⟨t,tt,it,jt⟩ := existsP
      rw [← count_singleton t]
      apply count_mono
      rintro y ⟨ty,iy,jy⟩
      apply Classical.byContradiction
      intro ne
      obtain ⟨a,da,ia,ya⟩ := iy
      obtain ⟨b,db,jb,yb⟩ := jy
      have ta := sub i t si it a da ia
      have tb := sub j t sj jt b db jb
      have ab : a ≠ b := fun e => f.tf i j b ⟨ij,jb,F.symm (e ▸ ia)⟩
      have sameMask (k) (dk : D x k) (tk : F.adj t k) : F.adj y k := by
        apply Classical.byContradiction
        intro miss
        let pair := fun n => n = a ∨ n = b
        have lo := count_disjoint_le (U := pair) (S := fun n => n = a) (T := fun n => n = b)
          (fun _ e => .inl e) (fun _ e => .inr e) (fun _ e e' => ab (e.symm.trans e'))
        rw [count_singleton,count_singleton] at lo
        have hi := count_lt (S := pair) (T := fun n => D x n ∧ F.adj t n)
          (fun _ h => h.elim (fun e => e.symm ▸ (show D x a ∧ F.adj t a from ⟨da,ta⟩))
            (fun e => e.symm ▸ (show D x b ∧ F.adj t b from ⟨db,tb⟩))) ⟨dk,tk⟩
          (fun h => miss (h.elim (fun e => e.symm ▸ ya) (fun e => e.symm ▸ yb)))
        change count pair < into F (D x) t at hi
        have := (large t tt).2
        omega
      have e := three f ax full (large y ty).1 (large t tt).1 (small i si).1 ne
        (different i y si ty) (different i t si tt)
        (fun e => f.tf y t a ⟨e,ta,F.symm ya⟩)
        (no i y ⟨a,da,ia,ya⟩) (large y ty).2 sameMask (sub i y si ⟨a,da,ia,ya⟩)
      exact no i t it e
    · rw [count_empty (fun y h => existsP ⟨y,h⟩)]
      exact Nat.zero_le _

private theorem smallEdges (tf : ∀ i j k, ¬ Tri F i j k) (n : count S ≤ 3) :
    edges (cut F S) ≤ 2 ∧ (count S ≤ 2 → edges (cut F S) ≤ 1) := by
  have upper (x) (sx : S x) : (into F S x : Int) ≤ 2 := by
    have := remote_count F sx
    omega
  have u := sumCap upper
  rw [countIntoSum] at u
  constructor
  · apply Int.le_of_not_gt
    intro lo
    have eq (x) (sx : S x) : into F S x = 2 := by
      have t := tight upper (by rw [countIntoSum, constSum (k := 2) (fun _ _ => rfl)]; omega) x sx
      omega
    obtain ⟨i,si⟩ := pick (S := S) (by omega)
    obtain ⟨j,sj,ij⟩ := pick (S := fun j => S j ∧ F.adj i j)
      (show 0 < into F S i by rw [eq i si]; decide)
    have dis := count_disjoint_le (U := S) (S := fun k => S k ∧ F.adj i k)
      (T := fun k => S k ∧ F.adj j k) (fun _ h => h.1) (fun _ h => h.1)
      (fun k a b => tf i j k ⟨ij,b.2,F.symm a.2⟩)
    change into F S i + into F S j ≤ count S at dis
    rw [eq i si,eq j sj] at dis
    omega
  · intro k
    have t := sumCap (S := S) (f := fun x => (into F S x : Int)) (k := 1)
      fun x sx => by have := remote_count F sx; omega
    rw [countIntoSum] at t
    omega

/-- Four vertices including an isolated vertex or the end of an
isolated edge span at most two edges in a triangle-free graph. -/
private theorem isolatedSmall (tf : ∀ i j k, ¬ Tri F i j k)
    (n : count S = 4) (sx : S x) (lo : into F S x ≤ 1)
    (adj : ∀ y, S y → F.adj x y → into F S y ≤ 1) : edges (cut F S) ≤ 2 := by
  have rem := remote_count F sx
  have h := smallEdges (S := remote F S x) tf (by omega)
  have e := remoteEdges tf sx
  have t := sumCap (S := fun z => S z ∧ F.adj x z) (f := fun y => (into F S y : Int))
    (k := 1) (fun y hy => Int.ofNat_le.mpr (adj y hy.1 hy.2))
  change _ ≤ (into F S x : Int) * 1 at t
  omega

/-- A four with cost three on seven positions cannot have a single
hit at either endpoint of an isolated edge. -/
theorem isolatedHit (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (ax : A x) (q : count (D x) = 4) (c : cost F W (D x) ≤ 3)
    (wy : W y) (low : into F W y ≤ 1)
    (adj : ∀ j, W j → F.adj y j → into F W j ≤ 1) : 2 ≤ into F (D x) y := by
  let S := fun i => W i ∧ into F (D x) i ≤ 1
  let T := fun i => W i ∧ 1 < into F (D x) i
  have full : count A + count (D x) = 14 := by omega
  have ns : count S = 4 := by
    have up : count S ≤ count (D x) := saturatedSingles f ax full
    have lo : (count W : Int) ≤ count S + cost F W (D x) := keep_single_cost F W (D x)
    omega
  have nt : 3 ≤ count T := by
    have cov := count_cover_le (U := W) (S := S) (T := T) (fun i h => by
      by_cases le : into F (D x) i ≤ 1
      · exact .inl ⟨h,le⟩
      · exact .inr ⟨h,Nat.lt_of_not_ge le⟩)
    omega
  have big (i) (hi : T i) : W i ∧ into F (D x) i = 2 := by
    have le (j) (_ : W j) : keep (T j) 1 ≤ max 0 ((into F (D x) j : Int) - 1) := by
      unfold keep
      split
      · have := (show T j by assumption).2
        omega
      · omega
    have eq : over W (fun j => keep (T j) 1) = count T := by
      rw [← indicator]
      apply total_congr
      intro j
      by_cases w : W j <;> simp [keep,T,w]
    have h := tight le (by rw [eq]; change cost F W (D x) ≤ _; omega) i hi.1
    rw [show keep (T i) 1 = 1 by simp [keep,hi]] at h
    exact ⟨hi.1,by omega⟩
  have e := distinctEdges f ax full (S := S) (fun _ h => h) (by omega) big
  have sub (i) : into F S i ≤ into F W i := count_mono fun _ h => ⟨h.1.1,h.2⟩
  apply Nat.le_of_not_lt
  intro small
  have := isolatedSmall f.tf ns (x := y) ⟨wy,Nat.le_of_lt_succ small⟩
    (Nat.le_trans (sub y) low) (fun j sj h => Nat.le_trans (sub j) (adj j sj.1 h))
  omega

private theorem sparseSeven (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (sparse : edges (cut F W) ≤ 6) : edges (cut F W) = 6 ∧
    ∃ y, W y ∧ into F W y = 1 ∧ ∀ j, W j → F.adj y j → into F W j ≤ 1 := by
  have lo (i) (hi : W i) : 1 ≤ into F W i := by
    have := degree3 f.tf (tenAlpha f a) hi
    omega
  have someY : ∃ y, W y ∧ into F W y = 1 := by
    apply Classical.byContradiction
    intro no
    have b := edgeAtLeast (k := 2) (F := F) (W := W) (fun i hi => by
      have := lo i hi
      have ne : into F W i ≠ 1 := fun e => no ⟨i,hi,e⟩
      omega)
    omega
  obtain ⟨i,hi,oneI⟩ := someY
  have nr := remote_count F hi
  have b := edgeAtLeast (k := 2) (F := F) (W := remote F W i) (fun j hj => by
    have := degree2 f.tf (remote_bound (tenAlpha f a) hi) hj
    omega)
  have e := remoteEdges f.tf hi
  have s := sumIntoMin lo (fun j => W j ∧ F.adj i j) (fun _ h => h.1)
  rw [show count (fun j => W j ∧ F.adj i j) = 1 from oneI] at s
  refine ⟨by omega,i,hi,oneI,?_⟩
  intro j hj ij
  apply Nat.le_of_not_lt
  intro deg
  have h := sumIntoPlus lo (fun j => W j ∧ F.adj i j) (fun k => k = j)
    (fun _ t => t.1) (fun _ t => t.symm ▸ (show W j ∧ F.adj i j from ⟨hj,ij⟩))
    (fun _ t => t.symm ▸ deg)
  rw [show count (fun j => W j ∧ F.adj i j) = 1 from oneI,count_singleton] at h
  omega

end Quad

/-- Three fours would need nine charges, forcing the six-edge base.
Each would have to charge the same degree-one vertex. -/
theorem excludeThree7 : Excludes 10 7 3 [(3,3)] := by
  intro F A W D f a z b n mem shape
  obtain ⟨I,J,ij,ja,bi,_,quads,_,_⟩ := shape
  simp at mem
  have ia (x) (hx : I x) := ja x (ij x hx)
  have low (x) (_ : A x) : keep (I x) 3 ≤ cost F W (D x) := by
    by_cases h : I x
    · have := quads x h
      have := saturatedCost f (ia x h) (by omega)
      simp [keep,h]
      omega
    · simpa [keep,h] using cost_nonneg F W (D x)
  have l : over A (fun x => keep (I x) 3) = 9 := by
    have eq : over A (fun x => keep (I x) 3) = total (fun x => keep (I x) 3) := by
      apply total_congr
      intro x
      by_cases h : I x <;> simp [keep,h]
      exact ia x h
    rw [eq,total_keep,bi,mem.1]
    decide
  have hi := charges f
  rw [deficit_eq,a,z] at hi
  have lower : over A (fun x => keep (I x) 3) ≤ over A (fun x => cost F W (D x)) := by
    apply total_le
    intro x
    by_cases ax : A x
    · simp only [keep,if_pos ax]
      exact low x ax
    · simp [keep,ax]
  obtain ⟨e,y,hy,d,adj⟩ := Quad.sparseSeven f a z (by omega)
  have ty (x) (hx : I x) : 2 ≤ into F (D x) y := by
    have eq := Eighteen.tight low (by omega) x (ia x hx)
    simp only [keep,if_pos hx] at eq
    exact Quad.isolatedHit f a z (ia x hx) (quads x hx) (by omega) hy (by omega) adj
  have many : (count I : Int) ≤ over A (fun x => max 0 ((into F (D x) y : Int) - 1)) := by
    rw [← indicator]
    apply total_le
    intro x
    by_cases h : I x
    · have := ty x h
      simp only [keep,if_pos h,if_pos (ia x h)]
      omega
    · simp only [keep,if_neg h]
      split <;> omega
  have := charge f y
  omega

end Erdos151.Order67.Private41
