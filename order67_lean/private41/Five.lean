import order67_lean.private41.Quad
import order67_lean.private41.Joint

/-! At degree nine with eleven positions, a five needs at least seven
charges. Six would leave five single hits and six doubles. The singles
would span at least six edges. Split them at the neighbourhood of a
vertex of degree at least three and apply exchange on both sides. -/

namespace Erdos151.Order67.Private41.Five
open Reduction Exterior41 Eighteen
open scoped Classical

variable {F : Host} {A W S T P B : Set67} {D : V → Set67} {x : V}

private theorem splitSingles (tf : ∀ i j k, ¬ Tri F i j k) (s : count S = 5)
    (dense : 6 ≤ edges (cut F S)) :
    ∃ P B : Set67, (∀ y, S y ↔ P y ∨ B y) ∧ (∀ y, P y → ¬ B y) ∧
    Independent F P ∧ Independent F B ∧ count P ≤ 2 := by
  have large : ∃ y, S y ∧ 3 ≤ into F S y := by
    apply Classical.byContradiction
    intro no
    have lo := sumCap (S := S) (f := fun y => (into F S y : Int)) (k := 2)
      (fun y sy => by have h : ¬3 ≤ into F S y := fun l => no ⟨y,sy,l⟩; omega)
    rw [countIntoSum,s] at lo
    omega
  obtain ⟨y,sy,many⟩ := large
  let P := fun i => S i ∧ ¬ F.adj y i
  let B := N F S y
  have split := count_disjoint_le (U := S) (S := P) (T := B)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ a b => a.2 b.2)
  change 3 ≤ count B at many
  have rem := remote_count F sy
  change count (remote F S y) + count B + 1 = count S at rem
  refine ⟨P,B,fun i => ⟨fun a => (Classical.em (F.adj y i)).symm.imp
    (fun e => ⟨a,e⟩) (fun e => ⟨a,e⟩),fun a => a.elim And.left And.left⟩,
    fun _ a b => a.2 b.2,?_,fun i j a b e => tf y i j ⟨a.2,e,F.symm b.2⟩,by omega⟩
  intro i j a b e
  have u : i ≠ y := fun eq => b.2 (eq ▸ e)
  have v : j ≠ y := fun eq => a.2 (eq ▸ F.symm e)
  have eq := one (A := remote F S y) (by omega) ⟨a.1,u,a.2⟩ ⟨b.1,v,b.2⟩
  exact F.loopless j (eq ▸ e)

private theorem sparseCross (f : Family F A W D) (a : count A = 9)
    (sub : ∀ y, S y → W y) (dense : 6 ≤ edges (cut F S))
    (part : ∀ y, S y ↔ P y ∨ B y) (dis : ∀ y, P y → ¬ B y)
    (ip : Independent F P) (ib : Independent F B) (np : count P ≤ 2) :
    count (fun i => W i ∧ ¬ S i ∧ ∃ j, P j ∧ F.adj i j) ≤ 2 ∧ count P = 2 := by
  let U := fun i => W i ∧ ¬ S i ∧ ∃ j, P j ∧ F.adj i j
  have sp (i) (pi : P i) := (part i).mpr (.inl pi)
  have sb (i) (bi : B i) := (part i).mpr (.inr bi)
  have cutEq : over S (fun i => (into F S i : Int)) =
      over P (fun i => (into F B i : Int)) + over B (fun i => (into F P i : Int)) := by
    unfold over
    rw [← total_add]
    apply total_congr
    intro i
    by_cases pi : P i
    · have eq : into F S i = into F B i := Nat.le_antisymm
        (count_mono fun j h => ⟨((part j).mp h.1).resolve_left (fun pj => ip i j pi pj h.2),h.2⟩)
        (count_mono fun j h => ⟨sb j h.1,h.2⟩)
      simp [keep,sp i pi,pi,dis i pi,eq]
    by_cases bi : B i
    · have eq : into F S i = into F P i := Nat.le_antisymm
        (count_mono fun j h => ⟨((part j).mp h.1).resolve_right (fun bj => ib i j bi bj h.2),h.2⟩)
        (count_mono fun j h => ⟨sp j h.1,h.2⟩)
      simp [keep,sb i bi,pi,bi,eq]
    · simp [keep,part,pi,bi]
  rw [countIntoSum,swap F P B] at cutEq
  have low : over B (fun i => (into F P i : Int)) + (count U : Int) ≤
      over W (fun i => (into F P i : Int)) := by
    unfold over
    rw [← indicator,← total_add]
    apply total_le
    intro i
    by_cases u : U i
    · obtain ⟨wi,no,j,pj,e⟩ := u
      have ge := count_mono (S := fun k => k = j) (T := fun k => P k ∧ F.adj i k)
        (fun _ eq => eq.symm ▸ (show P j ∧ F.adj i j from ⟨pj,e⟩))
      rw [count_singleton] at ge
      have bi : ¬ B i := fun b => no (sb i b)
      simp only [keep,if_neg bi,if_pos wi,if_pos (show U i from ⟨wi,no,j,pj,e⟩)]
      change 1 ≤ into F P i at ge
      omega
    · by_cases b : B i
      · simp [keep,b,u,sub i (sb i b)]
      · by_cases wi : W i <;> simp [keep,b,u,wi]
  rw [swap F W P] at low
  have upper := sumCap (S := P) (k := 4) (f := fun i => (into F W i : Int)) (fun i _ => by
    have hi := degree_top f.tf (W := W) (h := 4)
      (fun L inc ind => by have := f.base L inc ind; omega) i
    omega)
  change count U ≤ 2 ∧ count P = 2
  omega

private def touched (F : Host) (P V₀ : Set67) : Set67 :=
  fun i => V₀ i ∧ ∃ j, P j ∧ F.adj j i

private theorem touchedSize (f : Family F A W D) (a : A x)
    (full : count A + count (D x) = 14)
    (inc : ∀ i, P i → W i ∧ into F (D x) i ≤ 1) (ip : Independent F P) :
    count (touched F P (D x)) = count P := by
  let L := (List.finRange 67).filter fun i => decide (P i)
  have hi := count_covered (S := touched F P (D x)) L
    (fun j i => D x i ∧ F.adj j i) 1
    (by
      rintro i ⟨di,j,pj,e⟩
      exact ⟨j,by simp [L,pj],di,e⟩)
    (fun j h => (inc j (by simpa [L] using h)).2)
  have lo := saturatedExchange f a full (R := touched F P (D x))
    (fun i p => (inc i p).1) ip (fun i _ p d e => ⟨d,i,p,e⟩)
  rw [Nat.one_mul] at hi
  exact Nat.le_antisymm hi lo

private theorem sharedHit (f : Family F A W D) (a : A x)
    (full : count A + count (D x) = 14)
    (inc : ∀ i, S i → W i ∧ into F (D x) i ≤ 1)
    {i j p : V} (si : S i) (sj : S j) (dp : D x p)
    (ip : F.adj i p) (jp : F.adj j p) : i = j := by
  let C := fun y => S y ∧ F.adj y p
  have lo := saturatedExchange f a full (S := C) (R := fun u => u = p)
    (fun y h => (inc y h.1).1) (fun u v h k e => f.tf u v p ⟨e,k.2,F.symm h.2⟩)
    (fun y _ h d e => one (A := fun z => D x z ∧ F.adj y z) (inc y h.1).2 ⟨d,e⟩ ⟨dp,h.2⟩)
  rw [count_singleton] at lo
  exact one lo ⟨si,ip⟩ ⟨sj,jp⟩

/-- Two hits at a vertex cannot both come from an independent block
of single hits. Their owners and the vertex would be an independent
triple using only those two hits. -/
private theorem avoidTwo (f : Family F A W D) (a : A x)
    (full : count A + count (D x) = 14)
    (inc : ∀ i, B i → W i ∧ into F (D x) i ≤ 1) (ib : Independent F B)
    (t : V) (wt : W t) (two : into F (D x) t = 2) :
    into F (touched F B (D x)) t ≤ 1 := by
  let R := fun u => D x u ∧ F.adj t u
  let K := touched F B (D x)
  let C := fun y => B y ∧ ∃ u, R u ∧ F.adj y u
  have low : (into F K t : Int) ≤ (count C : Int) := by
    have l : (into F K t : Int) ≤ over R (fun u => (into F C u : Int)) := by
      unfold over into
      rw [← indicator (fun y => K y ∧ F.adj t y)]
      apply total_le
      intro u
      by_cases h : K u ∧ F.adj t u
      · have ru : R u := ⟨h.1.1,h.2⟩
        obtain ⟨i,bi,e⟩ := h.1.2
        have ge := count_mono (S := fun y => y = i) (T := fun y => C y ∧ F.adj u y)
          (fun _ eq => eq.symm ▸ (show C i ∧ F.adj u i from ⟨⟨bi,u,ru,e⟩,F.symm e⟩))
        rw [count_singleton] at ge
        simp only [keep,if_pos h,if_pos ru]
        omega
      · simp only [keep,if_neg h]
        split <;> omega
    rw [swap F R C] at l
    have h := sumCap (S := C) (k := 1) (f := fun i => (into F R i : Int)) (fun i ci => by
      have le : into F R i ≤ into F (D x) i := count_mono (fun _ u => ⟨u.1.1,u.2⟩)
      have := (inc i ci.1).2
      omega)
    omega
  let Q := fun i => C i ∨ i = t
  have non (i) (ci : C i) : ¬ F.adj i t := by
    obtain ⟨_,u,r,e⟩ := ci
    exact fun h => f.tf i t u ⟨h,r.2,F.symm e⟩
  have ind : Independent F Q := by
    rintro i j (h|rfl) (k|rfl)
    · exact ib i j h.1 k.1
    · exact non i h
    · exact fun e => non j k (F.symm e)
    · exact F.loopless _
  have hi := saturatedExchange f a full (R := R)
    (fun i h => h.elim (fun c => (inc i c.1).1) (fun e => e.symm ▸ wt)) ind (by
      rintro i p (⟨bi,u,ru,e⟩|rfl) d ip
      · have eq := one (A := fun y => D x y ∧ F.adj i y) (inc i bi).2 ⟨d,ip⟩ ⟨ru.1,e⟩
        exact eq.symm ▸ ru
      · exact ⟨d,ip⟩)
  have strict := count_lt (S := C) (T := Q) (fun _ h => .inl h) (v := t) (.inr rfl)
    (fun c => by have := (inc t c.1).2; omega)
  change count R = 2 at two
  change into F K t ≤ 1
  omega

private theorem tooMany (f : Family F A W D) (a : A x)
    (full : count A + count (D x) = 14) (five : count (D x) = 5)
    (s : count S = 5) (small : ∀ i, S i → W i ∧ into F (D x) i ≤ 1)
    (t : count T = 6) (large : ∀ i, T i → W i ∧ into F (D x) i = 2) : False := by
  have e := Quad.distinctEdges f a full small (s.trans five.symm) large
  have d : 6 ≤ edges (cut F S) := by omega
  obtain ⟨P,B,part,dis,ip,ib,np⟩ := splitSingles f.tf s d
  let U := fun i => W i ∧ ¬ S i ∧ ∃ j, P j ∧ F.adj i j
  let M := fun i => T i ∧ ∀ j, P j → ¬ F.adj i j
  have low : 4 ≤ count M := by
    have cover := count_cover_le (U := T) (S := U) (T := M) (by
      intro i h
      by_cases p : ∃ j, P j ∧ F.adj i j
      · exact .inl ⟨(large i h).1,fun si => by
          have := (large i h).2
          have := (small i si).2
          omega,p⟩
      · exact .inr ⟨h,fun j pj e => p ⟨j,pj,e⟩⟩)
    have hi : count U ≤ 2 :=
      (sparseCross f (by omega) (fun i h => (small i h).1) d part dis ip ib np).1
    omega
  let H := touched F P (D x)
  let K := touched F B (D x)
  have sp (i) (p : P i) := (part i).mpr (.inl p)
  have sb (i) (b : B i) := (part i).mpr (.inr b)
  have hi := sparseCross f (by omega) (fun i h => (small i h).1) d part dis ip ib np
  have nH : count H = count P := touchedSize f a full (fun i h => small i (sp i h)) ip
  have nK : count K = count B := touchedSize f a full (fun i h => small i (sb i h)) ib
  have sz := count_cover_le (U := S) (S := P) (T := B) (fun i h => (part i).mp h)
  have sz' := count_disjoint_le sp sb dis
  have dk (i) (di : D x i) : H i ∨ K i := by
    apply Classical.byContradiction
    intro none
    let C := fun j => H j ∨ K j
    have lt := count_lt (S := C) (T := D x) (fun _ h => h.elim And.left And.left) di none
    have lo := count_disjoint_le (S := H) (T := K) (U := C)
      (fun _ h => .inl h) (fun _ h => .inr h) (by
        rintro u ⟨du,j,pj,ej⟩ ⟨_,k,bk,ek⟩
        have eq := sharedHit f a full small (sp j pj) (sb k bk) du ej ek
        exact dis k (eq ▸ pj) bk)
    omega
  have exchange (R J : Set67) (inc : ∀ i, R i → M i) (ind : Independent F R)
      (hit : ∀ i j, R i → K j → F.adj i j → J j) : count R ≤ count J := by
    let Y := fun i => R i ∨ P i
    have sub (i) (h : Y i) : W i := h.elim
      (fun r => (large i (inc i r).1).1) (fun p => (small i (sp i p)).1)
    have safe : Independent F Y := by
      rintro i j (ri|pi) (rj|pj)
      · exact ind i j ri rj
      · exact (inc i ri).2 j pj
      · exact fun e => (inc j rj).2 i pi (F.symm e)
      · exact ip i j pi pj
    let C := fun j => H j ∨ J j
    have test := saturatedExchange f a full (R := C) sub safe (by
      rintro i j (ri|pi) dj ij
      · exact (dk j dj).imp_right (fun k => hit i j ri k ij)
      · exact .inl ⟨dj,i,pi,ij⟩)
    have add := count_disjoint_le (U := Y) (S := R) (T := P)
      (fun _ h => .inl h) (fun _ h => .inr h) (by
        intro i r p
        have := (small i (sp i p)).2
        have := (large i (inc i r).1).2
        omega)
    have cover := count_cover_le (U := C) (S := H) (T := J) (fun _ h => h)
    omega
  let L := (List.finRange 67).filter fun j => decide (K j)
  have mem (j) : j ∈ L ↔ K j := by simp [L]
  have len : L.length = count K := by simp [L,count]
  have cover (i) (h : M i) : ∃ j ∈ L, M i ∧ F.adj i j := by
    apply Classical.byContradiction
    intro no
    have impossible := exchange (fun z => z = i) (fun _ => False)
      (fun _ eq => eq.symm ▸ h) (by rintro _ _ rfl rfl; exact F.loopless _)
      (fun _ j eq kj e => no ⟨j,(mem j).mpr kj,h,eq ▸ e⟩)
    rw [count_singleton,count_empty (fun _ h => h)] at impossible
    omega
  have single (j) (hj : j ∈ L) : count (fun i => M i ∧ F.adj i j) ≤ 1 := by
    rw [← count_singleton j]
    apply exchange _ _ (fun _ h => h.1)
      (fun i k p q e => f.tf i k j ⟨e,q.2,F.symm p.2⟩)
    intro i k h kk e
    have l := large i h.1.1
    have oneK : into F K i ≤ 1 := avoidTwo f a full (fun y b => small y (sb y b)) ib i l.1 l.2
    exact one (A := fun u => K u ∧ F.adj i u) oneK ⟨kk,e⟩ ⟨(mem j).mp hj,h.2⟩
  have verySmall := count_covered L (fun j i => M i ∧ F.adj i j) 1 cover single
  rw [len] at verySmall
  omega

/-- The singleton injection alone gives six. Equality is impossible by
the two side exchanges of the six-edge graph. -/
theorem costSeven (f : Family F A W D) (n : count A = 9) (z : count W = 11)
    (a : A x) (five : count (D x) = 5) : 7 ≤ cost F W (D x) := by
  apply Int.le_of_not_gt
  intro lo
  let S := fun i => W i ∧ into F (D x) i ≤ 1
  let T := fun i => W i ∧ 1 < into F (D x) i
  have full : count A + count (D x) = 14 := by omega
  have hi : count S ≤ count (D x) := saturatedSingles f a full
  have sum := count_disjoint_le (S := S) (T := T) (U := W)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ u v => Nat.not_lt_of_ge u.2 v.2)
  have cover := count_cover_le (U := W) (S := S) (T := T)
    (fun i w => ((Classical.em (into F (D x) i ≤ 1)).imp_right Nat.lt_of_not_ge).imp (fun h => ⟨w,h⟩) (fun h => ⟨w,h⟩))
  have bound : (count W : Int) ≤ (count S : Int) + cost F W (D x) := keep_single_cost F W (D x)
  apply tooMany f a full five (S := S) (by omega) (fun _ h => h) (T := T) (by omega)
  intro i t
  refine ⟨t.1,?_⟩
  let pay := fun j => max 0 ((into F (D x) j : Int) - 1)
  have le (j) (_ : W j) : keep (T j) 1 ≤ pay j := by
    unfold keep pay
    split
    · have := (show T j from by assumption).2
      omega
    · omega
  have test : over W (fun j => keep (T j) 1) = (count T : Int) := by
    rw [← indicator]
    apply total_congr
    intro j
    by_cases u : T j <;> simp [keep,u]
    exact u.1
  have cap : over W pay ≤ over W (fun j => keep (T j) 1) := by
    rw [test]
    change cost F W (D x) ≤ _
    omega
  have := tight le cap i t.1
  simp only [keep,if_pos t,pay] at this
  omega

/-- Two fives force the sparse end of the eleven-position base. -/
theorem twoFiveSparse (f : Family F A W D) (n : count A = 9) (z : count W = 11)
    (shape : ExactShape A D 4 2 2) : edges (cut F W) ≤ 15 := by
  obtain ⟨I,J,ij,ja,bi,_,five,_,_⟩ := shape
  have low : (count I : Int) * 7 ≤ over A (fun i => cost F W (D i)) := by
    rw [← total_keep]
    apply total_le
    intro i
    by_cases h : I i
    · have ax := ja i (ij i h)
      simp [keep,h,ax,costSeven f n z ax (five i h)]
    · simp only [keep,if_neg h]
      split
      · exact cost_nonneg ..
      · exact Int.le_refl _
  have hi := charges f
  rw [deficit_eq,n,z] at hi
  omega

/-- Two degree-two neighbours of the same vertex are impossible. After
removing the first and its neighbours, the second would have degree at
most one in an eight-vertex graph of independence at most three. -/
theorem dense11 (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ R : Set67, (∀ y, R y → W y) → Independent F R → count R ≤ 4)
    (n : count W = 11) : 15 ≤ edges (cut F W) := by
  have lo (i) (wi : W i) : 2 ≤ into F W i := by have := degree4 tf bound wi; omega
  by_cases some2 : ∃ i, W i ∧ into F W i = 2
  · obtain ⟨i,wi,d⟩ := some2
    let L := N F W i
    have len : count L = 2 := d
    have big : ∃ j, L j ∧ 2 < into F W j := by
      apply Classical.byContradiction
      intro no
      have two (j) (lj : L j) : into F W j = 2 :=
        Nat.le_antisymm (Nat.le_of_not_gt (fun g => no ⟨j,lj,g⟩)) (lo j lj.1)
      obtain ⟨u,lu⟩ := pick (S := L) (by omega)
      have other : ∃ v, L v ∧ v ≠ u := by
        apply Classical.byContradiction
        intro none
        have m := count_mono (S := L) (T := fun v => v = u)
          (fun v h => Classical.byContradiction fun off => none ⟨v,h,off⟩)
        rw [count_singleton] at m
        omega
      obtain ⟨v,lv,ne⟩ := other
      have rv : remote F W u v :=
        ⟨lv.1,ne,fun e => tf i u v ⟨lu.2,e,F.symm lv.2⟩⟩
      have less : into F (remote F W u) v < into F W v :=
        count_lt (fun _ h => ⟨h.1.1,h.2⟩) (v := i) ⟨wi,F.symm lv.2⟩
          (fun h => h.1.2.2 (F.symm lu.2))
      have := two u lu
      have := two v lv
      have := remote_count F lu.1
      have := degree3 tf (remote_bound bound lu.1) rv
      omega
    obtain ⟨j,lj,many⟩ := big
    have sum := sumIntoPlus lo L (fun k => k = j) (fun _ h => h.1)
      (fun _ e => e.symm ▸ lj) (fun _ e => e.symm ▸ many)
    rw [count_singleton,len] at sum
    have := remote_count F wi
    have := dense8 tf (remote_bound bound wi) (by omega)
    have e := remoteEdges tf wi
    change edges (cut F W) = edges (cut F (remote F W i)) +
      over L (fun y => (into F W y : Int)) at e
    omega
  · have lower (i) (wi : W i) : 3 ≤ into F W i := by
      have := lo i wi
      have h : into F W i ≠ 2 := fun e => some2 ⟨i,wi,e⟩
      omega
    have h := edgeAtLeast lower
    rw [n] at h
    omega

theorem twoFiveEdges (f : Family F A W D) (n : count A = 9) (z : count W = 11)
    (shape : ExactShape A D 4 2 2) : edges (cut F W) = 15 :=
  Int.le_antisymm (twoFiveSparse f n z shape)
    (dense11 f.tf (fun _ s i => by have := f.base _ s i; omega) z)

/-- The minimum costs of a four and a five are two and seven.
The three shapes therefore require respectively 15, 15–16 and 15–18
edges in the base. All pairs refer to the same base. -/
theorem edgeBand (f : Family F A W D) (a : count A = 9) (z : count W = 11)
    {b n : Nat} (shape : ExactShape A D 4 b n) :
    15 ≤ edges (cut F W) ∧ 2 * edges (cut F W) + 5 * (b : Int) + 2 * (n : Int) ≤ 44 := by
  obtain ⟨I,J,ij,ja,bi,nj,five,four,_⟩ := shape
  have low : (count I : Int) * 5 + (count J : Int) * 2 ≤ over A (fun i => cost F W (D i)) := by
    rw [← total_keep,← total_keep,← total_add]
    apply total_le
    intro i
    by_cases h : I i
    · have ax := ja i (ij i h)
      have := costSeven f a z ax (five i h)
      simp only [keep,if_pos h,if_pos (ij i h),if_pos ax]
      omega
    by_cases j : J i
    · have ax := ja i j
      have := four i j h
      have := nearFullCost f i ax (by omega)
      simp only [keep,if_neg h,if_pos j,if_pos ax]
      omega
    · simp only [keep,if_neg h,if_neg j]
      have := cost_nonneg F W (D i)
      split <;> omega
  have hi := charges f
  rw [deficit_eq,a,z] at hi
  exact ⟨dense11 f.tf (fun _ s i => by have := f.base _ s i; omega) z,by omega⟩

/-- Replace the incidences of a spare label with a star to the group.
No other incidences change. -/
private def rooted (F : Host) (B : Set67) (r : V) (off : ¬ B r) : Host where
  adj i j := (i = r ∧ B j) ∨ (j = r ∧ B i) ∨ (i ≠ r ∧ j ≠ r ∧ F.adj i j)
  symm := by
    rintro _ _ (h|h|h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨h.2.1,h.1,F.symm h.2.2⟩)
  loopless := by
    rintro i (h|h|h)
    · exact off (h.1 ▸ h.2)
    · exact off (h.1 ▸ h.2)
    · exact F.loopless i h.2.2

/-- One five, together with an added vertex seeing precisely its members,
is an ordinary independence-five graph on seventeen vertices. -/
theorem addRoot (f : Family F A W D) (a : count A = 9) (z : count W = 11)
    (ax : A x) (five : count (D x) = 5) :
    ∃ G U, Seventeen.Base G U ∧
      edges (cut G U) ≤ edges (cut F W) + 16 + cost F W (D x) := by
  let B := D x
  change count B = 5 at five
  have dis (y) (b : B y) : ¬ W y := f.dis x y ax b
  have fresh : ∃ r, ¬ W r ∧ ¬ B r := by
    apply Classical.byContradiction
    intro no
    have hi := count_cover_le (S := W) (T := B) (U := fun _ => True) (fun i _ =>
      Classical.or_iff_not_imp_left.mpr fun u =>
        Classical.byContradiction fun v => no ⟨i,u,v⟩)
    rw [count_all] at hi
    omega
  obtain ⟨r,rw0,rb⟩ := fresh
  let G := rooted F B r rb
  let U := fun i => i = r ∨ W i ∨ B i
  have ur : U r := .inl rfl
  have wb (i) (h : W i) : i ≠ r := fun e => rw0 (e ▸ h)
  have bb (i) (h : B i) : i ≠ r := fun e => rb (e ▸ h)
  have star (i) : G.adj r i ↔ B i := by simp [G,rooted,rb]
  have sub (i j) (ir : i ≠ r) (jr : j ≠ r) : G.adj i j ↔ F.adj i j := by
    simp [G,rooted,ir,jr]
  have center (i j) (t : Tri G r i j) : False := by
    have bi := (star i).mp t.1
    have bj := (star j).mp (G.symm t.2.2)
    exact f.ind x ax i j bi bj ((sub i j (bb i bi) (bb j bj)).mp t.2.1)
  have free (i j k) (t : Tri G i j k) : False := by
    by_cases ir : i = r
    · exact center _ _ (ir ▸ t)
    by_cases jr : j = r
    · exact center _ _ (jr ▸ t.rotate)
    by_cases kr : k = r
    · exact center _ _ (kr ▸ t.rotate.rotate)
    exact f.tf i j k ⟨(sub i j ir jr).mp t.1,(sub j k jr kr).mp t.2.1,(sub k i kr ir).mp t.2.2⟩
  have rem : remote G U r = W := by
    funext i
    exact propext ⟨fun h => ((h.1.resolve_left h.2.1).resolve_right
      (fun b => h.2.2 ((star i).mpr b))),fun w => ⟨.inr (.inl w),wb i w,
        fun e => dis i ((star i).mp e) w⟩⟩
  have nbr : (fun y => U y ∧ G.adj r y) = B := by
    funext i
    exact propext ⟨fun h => (star i).mp h.2,fun b => ⟨.inr (.inr b),(star i).mpr b⟩⟩
  have size : count U = 17 := by
    have h := remote_count G ur
    unfold into at h
    rw [nbr,rem,z,five] at h
    omega
  have base : Seventeen.Base G U := by
    refine ⟨free,?_,size⟩
    intro S s ind
    let T := fun i => S i ∧ i ≠ r
    have ok : Independent F T := fun i j h k e =>
      ind i j h.1 k.1 ((sub i j h.2 k.2).mpr e)
    by_cases sr : S r
    · have c := count_cover_le (U := S) (S := T) (T := fun i => i = r)
        (fun i h => (Classical.em (i = r)).symm.imp_left fun n => ⟨h,n⟩)
      rw [count_singleton] at c
      have := f.base T (fun i h => ((s i h.1).resolve_left h.2).resolve_right
        (fun b => ind r i sr h.1 ((star i).mpr b))) ok
      omega
    · have eq : T = S := funext fun i => propext ⟨And.left,fun si => ⟨si,fun e => sr (e ▸ si)⟩⟩
      have cap := f.bound (fun i => i = x) (fun _ e => e.symm ▸ ax) T
        (fun i h => ((s i h.1).resolve_left h.2).imp_right (fun b => ⟨x,rfl,b⟩)) ok
      rw [count_singleton,eq] at cap
      omega
  have cuts : cut G W = cut F W := Graph.ext
    (fun i j h => ⟨(sub i j (wb i h.2.1) (wb j h.2.2)).mp h.1,h.2⟩)
    (fun i j h => ⟨(sub i j (wb i h.2.1) (wb j h.2.2)).mpr h.1,h.2⟩)
  have join := remoteEdges free ur
  rw [rem,nbr,cuts] at join
  have upper : over B (fun i => (into G U i : Int)) ≤
      over B (fun i => (into F W i : Int)) + count B := by
    unfold over
    rw [← indicator,← total_add]
    apply total_le
    intro i
    by_cases bi : B i
    · have c := count_cover_le (U := fun j => U j ∧ G.adj i j)
        (S := fun j => W j ∧ F.adj i j) (T := fun j => j = r) (by
          rintro j ⟨e|w|b,h⟩
          · exact .inr e
          · exact .inl ⟨w,(sub i j (bb i bi) (wb j w)).mp h⟩
          · exact (f.ind x ax i j bi b ((sub i j (bb i bi) (bb j b)).mp h)).elim)
      rw [count_singleton] at c
      change into G U i ≤ into F W i + 1 at c
      simp only [keep,if_pos bi]
      omega
    · simp [keep,bi]
  rw [swap F B W] at upper
  have top : over W (fun i => (into F B i : Int)) ≤ (count W : Int) + cost F W B := by
    unfold cost over
    rw [← indicator,← total_add]
    apply total_le
    intro i
    by_cases w : W i <;> simp [keep,w]
    omega
  refine ⟨G,U,base,?_⟩
  change edges (cut G U) ≤ edges (cut F W) + 16 + cost F W B
  omega

/-- A five must support the full density on the enlarged graph. -/
theorem rootedCost (dense : ∀ {G U}, Seventeen.Base G U → 40 ≤ edges (cut G U))
    (f : Family F A W D) (a : count A = 9) (z : count W = 11)
    (ax : A x) (five : count (D x) = 5) :
    24 - edges (cut F W) ≤ cost F W (D x) := by
  obtain ⟨_,_,b,h⟩ := addRoot f a z ax five
  have := dense b
  omega

/-- Two fives need at least four more charges than are available,
independently of the density of the eleven-vertex base. -/
theorem noTwoFives (dense : ∀ {G U}, Seventeen.Base G U → 40 ≤ edges (cut G U)) :
    Excludes 9 11 4 [(2,2)] := by
  intro F A W D f a z b n mem shape
  obtain ⟨I,J,ij,ja,bi,_,five,_,_⟩ := shape
  simp at mem
  have low : (count I : Int) * (24 - edges (cut F W)) ≤ over A (fun i => cost F W (D i)) := by
    rw [← total_keep]
    apply total_le
    intro i
    by_cases h : I i
    · have ax := ja i (ij i h)
      simp only [keep,if_pos h,if_pos ax]
      exact rootedCost dense f a z ax (five i h)
    · simp only [keep,if_neg h]
      split
      · exact cost_nonneg ..
      · exact Int.le_refl _
  have hi := charges f
  rw [deficit_eq,a,z] at hi
  rw [bi,mem.1] at low
  omega

/-- Only the one-five and all-four tests survive. In addition to the mask
and pair checks, restrict the base and each group by the proved prices. -/
def PairTest11 : Prop :=
  ∀ {M : Host} {A W : Set67} {D : V → Set67}, PairTested M A W D →
    (∀ u v, M.adj u v → W u ∨ W v) → count A = 9 → count W = 11 →
    ∀ b n : Nat, (b,n) ∈ [(1,3),(0,4)] →
    15 ≤ edges (cut M W) → 2 * edges (cut M W) + 5 * (b : Int) + 2 * (n : Int) ≤ 44 →
    (∀ x, A x → count (D x) = 5 → 24 - edges (cut M W) ≤ cost M W (D x)) →
    (∀ x, A x → count (D x) = 4 → 2 ≤ cost M W (D x)) →
    ¬ ExactShape A D 4 b n

theorem excludes (dense : ∀ {G U}, Seventeen.Base G U → 40 ≤ edges (cut G U))
    (test : PairTest11) : Excludes 9 11 4 [(2,2),(1,3),(0,4)] := by
  intro F A W D f a z b n m shape
  rcases List.mem_cons.mp m with e|m
  · exact noTwoFives dense f a z b n (List.mem_cons.mpr (.inl e)) shape
  have le : cut (masks F W) W = cut F W := Graph.ext
    (fun _ _ h => ⟨h.1.2,h.2⟩) (fun _ _ h => ⟨⟨.inl h.2.1,h.1⟩,h.2⟩)
  have eq (x : V) : cost (masks F W) W (D x) = cost F W (D x) := by
    unfold cost over
    apply total_congr
    intro i
    by_cases wi : W i
    · have same : into (masks F W) (D x) i = into F (D x) i := Nat.le_antisymm
        (count_mono (fun _ h => ⟨h.1,h.2.2⟩))
        (count_mono (fun _ h => ⟨h.1,.inl wi,h.2⟩))
      simp only [same]
    · simp [keep,wi]
  have band := edgeBand f a z shape
  apply test (projectPair f) (fun _ _ h => h.1) a z b n m _ _ _ _ shape
  · rw [le]; exact band.1
  · rw [le]; exact band.2
  · intro i h fi
    rw [eq,le]
    exact rootedCost dense f a z h fi
  · intro i h fo
    rw [eq]
    have := nearFullCost f i h (by omega)
    omega

end Erdos151.Order67.Private41.Five
