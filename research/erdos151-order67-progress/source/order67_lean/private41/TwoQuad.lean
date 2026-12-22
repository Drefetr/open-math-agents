import order67_lean.private41.Quad
import order67_lean.private41.Cost

/-! On seven positions a triple using no charge misses a centre of
degree three. With two fours the base must then have exactly seven
edges. -/
namespace Erdos151.Order67.Private41.TwoQuad
open Reduction Exterior41 Eighteen

variable {F : Host} {A W I J : Set67} {D : V → Set67} {x y r : V}

private theorem alpha (f : Family F A W D) (a : count A = 10) :
    ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ 3 := by
  intro S sub ind
  have := f.base S sub ind
  omega

theorem centre (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (ax : A x) (t : count (D x) = 3) (cost0 : cost F W (D x) ≤ 0) :
    ∃ r, W r ∧ (∀ p, D x p → ¬ F.adj p r) ∧ into F W r = 3 := by
  obtain ⟨T,sub,Tn,oneT⟩ := extract_masks (B := D x) (F := F) (W := W) (by omega)
  have eq : T = D x := by
    funext i
    exact propext ⟨sub i,fun h => Classical.byContradiction fun no =>
      (show ¬ count T < count (D x) by omega) (count_lt sub h no)⟩
  subst T
  have bound (p) (dp : D x p) : (into F W p : Int) ≤ 2 := by
    let H := fun q => D x q ∧ q ≠ p
    let M := fun y => W y ∧ F.adj p y
    let U := fun y => H y ∨ M y
    have sep (q y) (h : H q) (m : M y) (e : F.adj q y) : False :=
      h.2 (one (A := fun i => D x i ∧ F.adj y i) (oneT y m.1)
        ⟨h.1,F.symm e⟩ ⟨dp,F.symm m.2⟩)
    have free : Independent F U := by
      rintro i j (hi|hi) (hj|hj)
      · exact f.ind x ax i j hi.1 hj.1
      · exact sep i j hi hj
      · exact fun e => sep j i hj hi (F.symm e)
      · exact fun e => f.tf p i j ⟨hi.2,e,F.symm hj.2⟩
    have low := count_disjoint_le (S := H) (T := M) (U := U)
      (fun _ h => .inl h) (fun _ h => .inr h) (fun y h m => f.dis x y ax h.1 m.1)
    have high := f.bound (fun p => p = x) (fun _ e => e.symm ▸ ax) U
      (fun y h => h.elim (fun u => .inr ⟨x,rfl,u.1⟩) (fun m => .inl m.1)) free
    rw [count_singleton] at high
    have n : count H + 1 = count (D x) := Rows.more dp
    change (count M : Int) ≤ 2
    omega
  have existsR : ∃ r, W r ∧ ∀ p, D x p → ¬ F.adj p r := by
    apply Classical.byContradiction
    intro no
    have u := sumCap bound
    rw [swap] at u
    have l : (count W : Int) ≤ over W (fun i => (into F (D x) i : Int)) := by
      rw [show (count W : Int) = total (fun y => keep (W y) 1) from (indicator _).symm]
      apply total_le
      intro i
      by_cases wi : W i
      · have pos : 0 < into F (D x) i := by
          apply Nat.lt_of_not_ge
          intro neg
          apply no
          refine ⟨i,wi,fun p h e => ?_⟩
          have b := count_mono (S := fun j => j = p) (T := fun j => D x j ∧ F.adj i j)
            (fun _ v => v.symm ▸ (show D x p ∧ F.adj i p from ⟨h,F.symm e⟩))
          rw [count_singleton] at b
          exact Nat.not_lt_of_ge neg b
        simp only [keep,if_pos wi]
        omega
      · simp [keep,wi]
    omega
  obtain ⟨i,wi,miss⟩ := existsR
  obtain ⟨B,bx,nb,g⟩ := missRestrict f x ax wi miss
  have same : (fun y => x = x ∧ D x y) = D x := by simp
  have singles := saturatedSingles g bx (by rw [same]; omega)
  rw [same] at singles
  have mono := count_mono (S := remote F W i)
    (T := fun y => remote F W i y ∧ into F (D x) y ≤ 1)
    (fun y h => ⟨h,oneT y h.1⟩)
  have := remote_count F wi
  have := degree_top f.tf (alpha f a) i
  exact ⟨i,wi,miss,by omega⟩

/-- A centre on a sparse base has three neighbours of degree two,
each with one edge into the three non-neighbours. -/
theorem centreEdges (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (wr : W r) (three : into F W r = 3) (sparse : edges (cut F W) ≤ 7) :
    edges (cut F W) = 7 ∧
    ∀ p, W p → F.adj r p → ∃ q, remote F W r q ∧ F.adj p q := by
  have top := alpha f a
  have lo (i) (wi : W i) : 1 ≤ into F W i := by
    have := degree3 f.tf top wi
    omega
  have leaf (i j) (wi : W i) (wj : W j) (l : into F W i = 1) (e : F.adj i j) :
      into F W j ≤ 2 := by
    have mr := remote_count F wi
    have me := edgeAtLeast (k := 2) (F := F) (W := remote F W i)
      (fun u h => by have := degree2 f.tf (remote_bound top wi) h; omega)
    have h := remoteEdges f.tf wi
    have eq := constSum (S := fun v => W v ∧ F.adj i v)
      (f := fun v => (into F W v : Int)) (k := (into F W j : Int))
      (fun v hv => by rw [one (A := fun u => W u ∧ F.adj i u) (Nat.le_of_eq l) hv ⟨wj,e⟩])
    rw [show count (fun v => W v ∧ F.adj i v) = 1 from l] at eq
    omega
  have n (p) (wp : W p) (rp : F.adj r p) : 2 ≤ into F W p := by
    have := lo p wp
    by_cases d : into F W p = 1
    · have := leaf p r wp wr d (F.symm rp)
      omega
    · omega
  have nr := remote_count F wr
  have erpos : 1 ≤ edges (cut F (remote F W r)) := by
    apply Int.le_of_not_gt
    intro neg
    have ind : Independent F (remote F W r) := by
      intro i j hi hj ij
      have h := sumIntoPlus (k := 0) (F := F) (W := remote F W r)
        (fun _ _ => Nat.zero_le _) (remote F W r) (fun u => u = i) (fun _ t => t)
        (fun _ e => e.symm ▸ hi) (by
          intro v eq
          subst v
          have b := count_mono (S := fun v => v = j) (T := fun v => remote F W r v ∧ F.adj i v)
            (fun _ e => e.symm ▸ (show remote F W r j ∧ F.adj i j from ⟨hj,ij⟩))
          rw [count_singleton] at b; exact b)
      rw [count_singleton,countIntoSum] at h
      omega
    have := remote_bound (h := 2) top wr _ (fun _ h => h) ind
    omega
  have h := remoteEdges f.tf wr
  have u : (count (fun p => W p ∧ F.adj r p) : Int) * 2 ≤
      over (fun p => W p ∧ F.adj r p) (fun p => (into F W p : Int)) := by
    rw [← total_keep]
    apply total_le
    intro p
    by_cases hp : W p ∧ F.adj r p
    · simp only [keep,if_pos hp]
      exact Int.ofNat_le.mpr (n p hp.1 hp.2)
    · simp [keep,hp]
  rw [show count (fun p => W p ∧ F.adj r p) = 3 from three] at u
  refine ⟨by omega,?_⟩
  intro p wp rp
  have two := n p wp rp
  obtain ⟨q,hq⟩ := pick (S := fun i => (W i ∧ F.adj p i) ∧ i ≠ r)
    (by have h := Rows.more (x := r) (S := fun i => W i ∧ F.adj p i) ⟨wr,F.symm rp⟩
        change count (fun i => (W i ∧ F.adj p i) ∧ i ≠ r) + 1 = into F W p at h
        exact Nat.lt_of_succ_lt_succ (by rw [← h] at two; exact two))
  exact ⟨q,⟨hq.1.1,hq.2,fun e => f.tf r p q ⟨rp,hq.1.2,F.symm e⟩⟩,hq.1.2⟩

/-- The remaining two-group problem. No simultaneous choices between
distinct triples or between the two fours are needed for this test. -/
structure ZeroPair (F : Host) (A W : Set67) (D : V → Set67) (x y r : V) : Prop where
  family : Family F A W D
  ten : count A = 10
  seven : count W = 7
  edges7 : edges (cut F W) = 7
  quad : A x
  triple : A y
  q : count (D x) = 4
  t : count (D y) = 3
  wr : W r
  d : into F W r = 3
  miss : ∀ p, D y p → ¬ F.adj p r
  sep : ∀ p, W p ∨ D x p → into F (D y) p ≤ 1

private theorem costSum {f : V → Int} (inc : ∀ x, I x → A x)
    (le : ∀ x, A x → 0 ≤ f x) (k : Int) (bound : ∀ x, I x → k ≤ f x) :
    (count I : Int) * k ≤ over A f := by
  rw [← total_keep]
  apply total_le
  intro x
  by_cases h : I x
  · simp [keep,h,inc x h,bound x h]
  · by_cases ax : A x <;> simp [keep,h,ax]
    exact le x ax

/-- A four spends at least ten of its twelve units on W, leaving
at most two repeated contacts into the remaining private groups. -/
theorem spare (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    (ax : A x) (q : count (D x) = 4) :
    over A (fun i => cost F (D x) (D i)) ≤ 2 := by
  have c := saturatedCost f ax (by omega)
  have raw : (count W : Int) + cost F W (D x) ≤ over W (fun i => (into F (D x) i : Int)) := by
    unfold cost over
    rw [← indicator,← total_add]
    apply total_le
    intro y
    by_cases wy : W y
    · have pos := saturatedExchange f ax (by omega) (S := fun i => i = y)
        (R := fun i => D x i ∧ F.adj y i) (fun _ e => e.symm ▸ wy)
        (by rintro _ _ rfl rfl; exact F.loopless _) (fun _ _ e h t => ⟨h,e ▸ t⟩)
      rw [count_singleton] at pos
      change 1 ≤ into F (D x) y at pos
      simp only [keep,if_pos wy]
      omega
    · simp [keep,wy]
  rw [swap] at raw
  have top : over A (fun i => cost F (D x) (D i)) + over (D x) (fun i => (into F W i : Int)) ≤
      (count (D x) : Int) * 3 := by
    unfold cost over
    simp only [take_out]
    rw [transpose, ← total_keep, ← total_add]
    apply total_le
    intro y
    have u := charge f y
    by_cases dy : D x y
    · simp only [keep,if_pos dy]
      simp only [over,keep] at u
      omega
    · simp [keep,dy]
  omega

/-- Once two fours are present, four triples force one whose masks
are disjoint on W and on any fixed one of the fours. This applies in
particular at two fours and seven triples, the first total above 30. -/
theorem reducePair (f : Family F A W D) (a : count A = 10) (z : count W = 7)
    {n : Nat} (many : 6 ≤ n) (shape : ExactShape A D 3 2 n) :
    ∃ x y r, ZeroPair F A W D x y r := by
  obtain ⟨I,J,ij,ja,bi,nj,quads,triples,_⟩ := shape
  let L := fun i => J i ∧ ¬ I i
  have la (i) (h : L i) := ja i h.1
  have ia (i) (h : I i) := ja i (ij i h)
  have nl : 4 ≤ count L := by
    have cov := count_cover_le (U := J) (S := I) (T := L)
      (fun i ji => (Classical.em (I i)).imp_right (fun t => ⟨ji,t⟩))
    omega
  have low (i) (h : I i) : 3 ≤ cost F W (D i) := by
    have q := quads i h
    have := saturatedCost f (ia i h) (by omega)
    omega
  have hi := charges f
  rw [deficit_eq,a,z] at hi
  have limit : (count I : Int) * 3 + over L (fun i => cost F W (D i)) ≤
      over A (fun i => cost F W (D i)) := by
    rw [← total_keep]
    unfold over
    rw [← total_add]
    apply total_le
    intro i
    by_cases h : I i
    · simp [keep,h,L,ia i h,low i h]
    · have := cost_nonneg F W (D i)
      by_cases u : L i
      · simp [keep,h,u,la i u]
      · by_cases ax : A i <;> simp [keep,h,u,ax,this]
  have nn := costSum (I := L) (A := L) (f := fun i => cost F W (D i))
    (fun _ h => h) (fun i _ => cost_nonneg _ _ _) 0 (fun i _ => cost_nonneg _ _ _)
  have sparse : edges (cut F W) ≤ 7 := by omega
  have e6 : 6 ≤ edges (cut F W) := by
    by_cases ge : ∀ i, W i → 2 ≤ into F W i
    · have := edgeAtLeast ge
      omega
    obtain ⟨i,fail⟩ := Classical.not_forall.mp ge
    obtain ⟨wi,l⟩ := Classical.not_imp.mp fail
    have lo (u) (wu : W u) : 1 ≤ into F W u := by
      have := degree3 f.tf (alpha f a) wu
      omega
    have := lo i wi
    have := remote_count F wi
    have := edgeAtLeast (k := 2) (W := remote F W i) (F := F)
      (fun j h => by have := degree2 f.tf (remote_bound (alpha f a) wi) h; omega)
    have s := sumIntoMin lo (fun j => W j ∧ F.adj i j) (fun _ h => h.1)
    change (into F W i : Int) * 1 ≤ _ at s
    have := remoteEdges f.tf wi
    omega
  have e7 : edges (cut F W) = 7 := by
    apply Classical.byContradiction
    intro ne
    have l := costSum (I := L) (A := L) (f := fun i => cost F W (D i))
      (fun _ h => h) (fun i _ => cost_nonneg _ _ _) 1 (by
        intro i h
        apply Int.le_of_not_gt
        intro bad
        obtain ⟨r,wr,_,deg⟩ := centre f a z (la i h) (triples i h.1 h.2) (by omega)
        exact ne (centreEdges f a z wr deg sparse).1)
    omega
  obtain ⟨x,ix⟩ := pick (S := I) (by omega)
  have budget := spare f a z (ia x ix) (quads x ix)
  have sub : over L (fun i => cost F (D x) (D i)) ≤ over A (fun i => cost F (D x) (D i)) := by
    apply total_le
    intro i
    by_cases h : L i
    · simp [keep,h,la i h]
    · have := cost_nonneg F (D x) (D i)
      by_cases ax : A i <;> simp [keep,h,ax,this]
  have existsY : ∃ i, L i ∧ cost F W (D i) + cost F (D x) (D i) ≤ 0 := by
    apply Classical.byContradiction
    intro no
    have h : (count L : Int) ≤ over L (fun i => cost F W (D i)) +
        over L (fun i => cost F (D x) (D i)) := by
      unfold over
      rw [← indicator,← total_add]
      apply total_le
      intro i
      by_cases h : L i
      · have nh : ¬ cost F W (D i) + cost F (D x) (D i) ≤ 0 := fun e => no ⟨i,h,e⟩
        simp only [keep,if_pos h]
        omega
      · simp [keep,h]
    omega
  obtain ⟨y,ly,c⟩ := existsY
  have := cost_nonneg F W (D y)
  have := cost_nonneg F (D x) (D y)
  have t := triples y ly.1 ly.2
  obtain ⟨r,wr,miss,deg⟩ := centre f a z (la y ly) t (by omega)
  refine ⟨x,y,r,f,a,z,e7,ia x ix,la y ly,quads x ix,t,wr,deg,miss,?_⟩
  have sep (U : Set67) (h : cost F U (D y) ≤ 0) (i) (ui : U i) : into F (D y) i ≤ 1 := by
    obtain ⟨T,ss,s,oneT⟩ := extract_masks (B := D y) (F := F) (W := U) (by omega)
    have eq : T = D y := by
      funext j
      exact propext ⟨ss j,fun hj => Classical.byContradiction fun no =>
        (show ¬ count T < count (D y) by omega) (count_lt ss hj no)⟩
    subst T
    exact oneT i ui
  intro i u
  exact u.elim (sep W (by omega) i) (sep (D x) (by omega) i)


namespace ZeroPair
variable {p q t c u : V}
variable (b : ZeroPair F A W D x y r)
include b

/-- Adjoining any unused members of the triple costs at most two
extra slots on the union, or one when the four is also omitted. -/
theorem extend (S H : Set67) (sub : ∀ i, S i → W i ∨ D x i)
    (ind : Independent F S) (th : ∀ i, H i → D y i)
    (sep : ∀ i j, S i → H j → ¬ F.adj i j) :
    count S + count H ≤ 5 ∧ ((∀ i, S i → W i) → count S + count H ≤ 4) := by
  let U := fun i => S i ∨ H i
  have f := b.family
  have xy : x ≠ y := by intro e; have := b.q; have := b.t; subst y; omega
  have free : Independent F U := by
    rintro i j (hi|hi) (hj|hj)
    · exact ind i j hi hj
    · exact sep i j hi hj
    · exact fun e => sep j i hj hi (F.symm e)
    · exact f.ind y b.triple i j (th i hi) (th j hj)
  have lo := count_disjoint_le (S := S) (T := H) (U := U)
    (fun _ h => .inl h) (fun _ h => .inr h) (fun i s h =>
      (sub i s).elim (f.dis y i b.triple (th i h))
        (fun z => xy (f.unique x y i b.quad b.triple z (th i h))))
  have a := b.ten
  constructor
  · let I := fun i => i = x ∨ i = y
    have hi := f.bound I (fun _ h => h.elim (fun e => e.symm ▸ b.quad)
      (fun e => e.symm ▸ b.triple)) U
      (fun i h => h.elim (fun s => (sub i s).imp_right (fun d => ⟨x,.inl rfl,d⟩))
        (fun t => .inr ⟨y,.inr rfl,th i t⟩)) free
    have up := count_cover_le (U := I) (S := fun i => i = x) (T := fun i => i = y)
      (fun _ h => h)
    rw [count_singleton,count_singleton] at up
    omega
  · intro sw
    have hi := f.bound (fun i => i = y) (fun _ e => e.symm ▸ b.triple) U
      (fun i h => h.elim (fun s => .inl (sw i s)) (fun t => .inr ⟨y,rfl,th i t⟩)) free
    rw [count_singleton] at hi
    omega

def only (F : Host) (B : Set67) (t i : V) : Prop := ∀ j, B j → j ≠ t → ¬ F.adj i j

theorem cell (dt : D y t) (S : Set67)
    (sub : ∀ i, S i → W i ∨ D x i) (ind : Independent F S)
    (oneT : ∀ i, S i → only F (D y) t i) :
    count S ≤ 3 ∧ ((∀ i, S i → W i) → count S ≤ 2) := by
  have n := Rows.more dt
  have nt := b.t
  have h := b.extend S (fun i => D y i ∧ i ≠ t) sub ind (fun _ h => h.1)
    (fun _ j s h => oneT _ s j h.1 h.2)
  rw [nt] at n
  have nn : count (fun i => D y i ∧ i ≠ t) = 2 := Nat.succ.inj n
  rw [nn] at h
  exact ⟨by omega,fun sw => by have := h.2 sw; omega⟩

theorem onlyHit (wu : W u ∨ D x u) (dt : D y t) (ut : F.adj u t) :
    only F (D y) t u :=
  fun _ h n e => n (one (A := fun k => D y k ∧ F.adj u k)
    (b.sep _ wu) ⟨h,e⟩ ⟨dt,ut⟩)

theorem coverR (w : W u) (no : ∀ t, D y t → ¬ F.adj u t) : into F W u = 3 := by
  obtain ⟨B,by',nb,g⟩ := missRestrict b.family y b.triple w
    (fun t h e => no t h (F.symm e))
  have same : (fun i => y = y ∧ D y i) = D y := by simp
  have a := b.ten
  have d := b.t
  have z := b.seven
  have singles := saturatedSingles g by' (by rw [same]; omega)
  rw [same] at singles
  have mono := count_mono (S := remote F W u)
    (T := fun i => remote F W u i ∧ into F (D y) i ≤ 1)
    (fun i h => ⟨h,b.sep _ (.inl h.1)⟩)
  have := remote_count F w
  have := degree_top b.family.tf (alpha b.family a) u
  omega

theorem degreeP (wp : W p) (rp : F.adj r p) : into F W p = 2 := by
  have h := centreEdges b.family b.ten b.seven b.wr b.d (Int.le_of_eq b.edges7)
  have lo (v) (w : W v) (e : F.adj r v) : 2 ≤ into F W v := by
    obtain ⟨i,ri,vi⟩ := h.2 v w e
    have two := count_disjoint_le (S := fun j => j = i) (T := fun j => j = r)
      (U := fun j => W j ∧ F.adj v j)
      (fun _ x => x.symm ▸ (show W i ∧ F.adj v i from ⟨ri.1,vi⟩))
      (fun _ x => x.symm ▸ (show W r ∧ F.adj v r from ⟨b.wr,F.symm e⟩))
      (fun _ i r => ri.2.1 (i.symm.trans r))
    rw [count_singleton,count_singleton] at two
    exact two
  have er := remoteEdges b.family.tf b.wr
  let P := fun i => W i ∧ F.adj r i
  have lower : (count P : Int) * 2 + count (fun j => j = p) ≤
      over P (fun i => (into F W i : Int)) ∨ into F W p = 2 := by
    by_cases h : into F W p = 2
    · exact .inr h
    left
    rw [← total_keep,← indicator,← total_add]
    apply total_le
    intro i
    by_cases eq : i = p
    · subst i
      have := lo p wp rp
      simp only [keep,if_true,if_pos (show P p from ⟨wp,rp⟩)]
      omega
    · by_cases hi : P i
      · have := lo i hi.1 hi.2
        simp only [keep,if_neg eq,if_pos hi]
        omega
      · simp [keep,hi,eq]
  rcases lower with l|d
  · rw [show count P = 3 from b.d,count_singleton] at l
    have nn : 0 ≤ edges (cut F (remote F W r)) := Int.natCast_nonneg _
    change _ = _ + over P _ at er
    rw [b.edges7] at er
    have zero : edges (cut F (remote F W r)) = 0 := by omega
    have ind : Independent F (remote F W r) := by
      intro i j hi hj ij
      have k := sumIntoPlus (k := 0) (F := F) (W := remote F W r)
        (fun _ _ => Nat.zero_le _) (remote F W r) (fun u => u = i) (fun _ t => t)
        (fun _ e => e.symm ▸ hi) (by
          intro v eq
          subst v
          have t := count_mono (S := fun v => v = j) (T := fun v => remote F W r v ∧ F.adj i v)
            (fun _ e => e.symm ▸ (show remote F W r j ∧ F.adj i j from ⟨hj,ij⟩))
          rw [count_singleton] at t; exact t)
      rw [count_singleton,countIntoSum,zero] at k
      omega
    have n := remote_count F b.wr
    rw [b.d,b.seven] at n
    have := remote_bound (h := 2) (alpha b.family b.ten) b.wr _ (fun _ h => h) ind
    omega
  · exact d


theorem assigned (wp : W p) (ne : p ≠ r) : ∃ t, D y t ∧ F.adj p t := by
  apply Classical.byContradiction
  intro no
  have miss : ∀ t, D y t → ¬ F.adj p t := fun t h e => no ⟨t,h,e⟩
  have n := b.coverR wp miss
  by_cases e : F.adj r p
  · have := b.degreeP wp e
    omega
  let S := fun i => i = p ∨ i = r
  have le := (b.extend S (D y) (by
    rintro _ (h|h)
    · exact .inl (h.symm ▸ wp)
    · exact .inl (h.symm ▸ b.wr)) (by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact F.loopless _
    · exact fun z => e (F.symm z)
    · exact e
    · exact F.loopless _) (fun _ h => h) (by
      rintro _ _ (rfl|rfl) h
      · exact miss _ h
      · exact fun z => b.miss _ h (F.symm z))).2
      (fun _ h => h.elim (fun u => u.symm ▸ wp) (fun u => u.symm ▸ b.wr))
  rw [b.t] at le
  exact ne (one (A := S) (by omega) (.inl rfl) (.inr rfl))

theorem two (dt : D y t) : into F W t = 2 := by
  have upper (i) (hi : D y i) : (into F W i : Int) ≤ 2 := by
    have h := (b.cell hi (fun u => W u ∧ F.adj i u) (fun _ h => .inl h.1)
      (fun _ _ s u e => b.family.tf _ _ _ ⟨s.2,e,F.symm u.2⟩)
      (fun _ h => b.onlyHit (.inl h.1) hi (F.symm h.2))).2 (fun _ h => h.1)
    exact Int.ofNat_le.mpr h
  have low : (count (fun i => W i ∧ i ≠ r) : Int) ≤ over W (fun i => (into F (D y) i : Int)) := by
    rw [← indicator]
    apply total_le
    intro i
    by_cases w : W i
    · by_cases n : i = r
      · simp [keep,n,b.wr]
      obtain ⟨j,hj,e⟩ := b.assigned w n
      have h := count_mono (S := fun u => u = j) (T := fun u => D y u ∧ F.adj i u)
        (fun _ h => h.symm ▸ (show D y j ∧ F.adj i j from ⟨hj,e⟩))
      rw [count_singleton] at h
      simp only [keep,if_pos (show W i ∧ i ≠ r from ⟨w,n⟩),if_pos w]
      exact Int.ofNat_le.mpr h
    · simp [keep,w]
  have eq := tight upper (by
    rw [constSum (k := 2) (fun _ _ => rfl),b.t,swap]
    have h := Rows.more b.wr
    rw [b.seven] at h
    omega) t dt
  omega

theorem mask (dt : D y t) : ∃ p q, W p ∧ F.adj r p ∧ F.adj p t ∧
    remote F W r q ∧ F.adj q t := by
  have ol (u) (h : D y u) : (into F (remote F W r) u : Int) ≤ 1 := by
    let S := fun v => remote F W r v ∧ F.adj u v
    let H := fun v => v = r ∨ S v
    have bound := (b.cell h H (fun _ s => .inl (s.elim (fun e => e.symm ▸ b.wr)
      (fun w => w.1.1))) (by
        rintro _ _ (rfl|a) (rfl|c)
        · exact F.loopless _
        · exact c.1.2.2
        · exact fun e => a.1.2.2 (F.symm e)
        · exact fun e => b.family.tf _ _ _ ⟨a.2,e,F.symm c.2⟩)
      (by
        rintro _ (rfl|h')
        · exact fun j hj _ e => b.miss j hj (F.symm e)
        · exact b.onlyHit (.inl h'.1.1) h (F.symm h'.2))).2
      (fun _ s => s.elim (fun e => e.symm ▸ b.wr) (fun w => w.1.1))
    have l := count_lt (S := S) (T := H) (fun _ s => .inr s) (v := r) (.inl rfl)
      (fun s => s.1.2.1 rfl)
    change (count S : Int) ≤ 1
    omega
  have qone : (into F (remote F W r) t : Int) = 1 := by
    apply tight ol _ t dt
    rw [constSum (k := 1) (fun _ _ => rfl),b.t,swap]
    have n := remote_count F b.wr
    rw [b.seven,b.d] at n
    have bound : (count (remote F W r) : Int) ≤
        over (remote F W r) (fun i => (into F (D y) i : Int)) := by
      rw [← indicator]
      apply total_le
      intro i
      by_cases h : remote F W r i
      · obtain ⟨j,hj,e⟩ := b.assigned h.1 h.2.1
        have l := count_mono (S := fun u => u = j) (T := fun u => D y u ∧ F.adj i u)
          (fun _ h => h.symm ▸ (show D y j ∧ F.adj i j from ⟨hj,e⟩))
        rw [count_singleton] at l
        simp only [keep,if_pos h]
        exact Int.ofNat_le.mpr l
      · simp [keep,h]
    omega
  obtain ⟨i,hi⟩ := pick (S := fun v => remote F W r v ∧ F.adj t v)
    (show 0 < into F (remote F W r) t by omega)
  apply Classical.byContradiction
  intro no
  have n : into F W t ≤ into F (remote F W r) t := by
    apply count_mono
    intro j h
    exact ⟨⟨h.1,fun e => b.miss t dt (e ▸ h.2),
      fun e => no ⟨j,i,h.1,e,F.symm h.2,hi.1,F.symm hi.2⟩⟩,h.2⟩
  have := b.two dt
  omega

def free (F : Host) (B : Set67) (i : V) : Prop := ∀ t, B t → ¬ F.adj i t

omit b in
private theorem few {S : Set67} (cap : count S ≤ 3)
    (hp : S p) (hq : S q) (pq : p ≠ q) {c' : V}
    (hc : S c) (hc' : S c') (cp : c ≠ p) (cq : c ≠ q)
    (c'p : c' ≠ p) (c'q : c' ≠ q) : c = c' := by
  have n := Rows.more hp
  have m := Rows.more (x := q) (S := fun i => S i ∧ i ≠ p) ⟨hq,Ne.symm pq⟩
  have lo : count (fun y => (S y ∧ y ≠ p) ∧ y ≠ q) ≤ 1 := by rw [← n] at cap; rw [← m] at cap; omega
  exact one lo ⟨⟨hc,cp⟩,cq⟩ ⟨⟨hc',c'p⟩,c'q⟩

theorem collision (dt : D y t) (wp : W p) (wq : W q) (pq : p ≠ q)
    (npq : ¬ F.adj p q) (op : only F (D y) t p) (oq : only F (D y) t q)
    {v : V} (dc : D x c) (dv : D x v)
    (oc : only F (D y) t c) (ov : only F (D y) t v)
    (cp : ¬ F.adj c p) (cq : ¬ F.adj c q) (vp : ¬ F.adj v p) (vq : ¬ F.adj v q) :
    c = v := by
  let B := fun i => D x i ∧ only F (D y) t i ∧ ¬ F.adj i p ∧ ¬ F.adj i q
  let S := fun i => i = p ∨ i = q ∨ B i
  have sub : ∀ i, S i → W i ∨ D x i := by
    rintro _ (h|h|h)
    · exact .inl (h.symm ▸ wp)
    · exact .inl (h.symm ▸ wq)
    · exact .inr h.1
  have o : ∀ i, S i → only F (D y) t i := by
    rintro _ (rfl|rfl|h)
    · exact op
    · exact oq
    · exact h.2.1
  have ind : Independent F S := by
    rintro _ _ (rfl|rfl|h) (rfl|rfl|k)
    · exact F.loopless _
    · exact npq
    · exact fun e => k.2.2.1 (F.symm e)
    · exact fun e => npq (F.symm e)
    · exact F.loopless _
    · exact fun e => k.2.2.2 (F.symm e)
    · exact h.2.2.1
    · exact h.2.2.2
    · exact b.family.ind _ b.quad _ _ h.1 k.1
  have ne (i j) (di : D x i) (wj : W j) : i ≠ j :=
    fun e => b.family.dis _ _ b.quad di (e.symm ▸ wj)
  exact few (b.cell dt S sub ind o).1 (.inl rfl) (.inr (.inl rfl)) pq
    (.inr (.inr ⟨dc,oc,cp,cq⟩)) (.inr (.inr ⟨dv,ov,vp,vq⟩))
    (ne _ _ dc wp) (ne _ _ dc wq) (ne _ _ dv wp) (ne _ _ dv wq)

theorem uniqueC (dt : D y t) {v : V} (dc : D x c) (dv : D x v)
    (ct : F.adj c t) (vt : F.adj v t) : c = v := by
  obtain ⟨i,j,wi,ri,it,rj,jt⟩ := b.mask dt
  have no (i j) (it : F.adj i t) (jt : F.adj j t) : ¬ F.adj i j :=
    fun e => b.family.tf i j t ⟨e,jt,F.symm it⟩
  exact b.collision dt wi rj.1 (fun e => rj.2.2 (e ▸ ri)) (no _ _ it jt)
    (b.onlyHit (.inl wi) dt it) (b.onlyHit (.inl rj.1) dt jt)
    dc dv (b.onlyHit (.inr dc) dt ct) (b.onlyHit (.inr dv) dt vt)
    (no _ _ ct it) (no _ _ ct jt) (no _ _ vt it) (no _ _ vt jt)

theorem emptyC : ∃ c, D x c ∧ free F (D y) c := by
  classical
  apply Classical.byContradiction
  intro none
  let L := (List.finRange 67).filter fun i => decide (D y i)
  have len : L.length = 3 := b.t
  have h := count_covered (S := D x) L (fun j i => D x i ∧ F.adj i j) 1
    (fun i di => Classical.byContradiction (fun no => none ⟨i,di,
      fun j dj e => no ⟨j,by simp [L,dj],di,e⟩⟩)) (by
        intro j hj
        have dj : D y j := by simpa [L] using hj
        by_cases hit : ∃ i, D x i ∧ F.adj i j
        · obtain ⟨i,di,ij⟩ := hit
          rw [← count_singleton i]
          exact count_mono fun _ h => b.uniqueC dj h.1 di h.2 ij
        · rw [count_empty (fun i h => hit ⟨i,h⟩)]
          decide)
  rw [len,b.q] at h
  omega

theorem gap (c) : ∃ q, remote F W r q ∧ ¬ F.adj c q := by
  apply Classical.byContradiction
  intro no
  have all (i) (h : remote F W r i) : F.adj c i :=
    Classical.byContradiction fun e => no ⟨i,h,e⟩
  have h := remote_bound (h := 2) (alpha b.family b.ten) b.wr
    (remote F W r) (fun _ h => h) (fun i j u v e =>
      b.family.tf c i j ⟨all i u,e,F.symm (all j v)⟩)
  have n := remote_count F b.wr
  rw [b.d,b.seven] at n
  omega

theorem extraC (dc : D x c) (dt : D y t) :
    ∃ v, D x v ∧ v ≠ c ∧ only F (D y) t v := by
  classical
  apply Classical.byContradiction
  intro no
  let L := (List.finRange 67).filter fun i => decide (D y i ∧ i ≠ t)
  have len : L.length + 1 = count (D y) := by simpa [L,count] using Rows.more dt
  have h := count_covered (S := fun i => D x i ∧ i ≠ c) L
    (fun j i => D x i ∧ F.adj i j) 1
    (fun i di => Classical.byContradiction (fun none => no ⟨i,di.1,di.2,
      fun j dj ne e => none ⟨j,by simp [L,dj,ne],di.1,e⟩⟩)) (by
        intro j hj
        have dj : D y j ∧ j ≠ t := by simpa [L] using hj
        by_cases hit : ∃ i, D x i ∧ F.adj i j
        · obtain ⟨i,di,ij⟩ := hit
          rw [← count_singleton i]
          exact count_mono fun _ h => b.uniqueC dj.1 h.1 di h.2 ij
        · rw [count_empty (fun i h => hit ⟨i,h⟩)]
          decide)
  have n : count (fun i => D x i ∧ i ≠ c) + 1 = count (D x) := Rows.more dc
  rw [b.q] at n
  rw [b.t] at len
  omega

theorem missedLabel (dc : D x c) (e : free F (D y) c) (cr : F.adj c r)
    (rq : remote F W r q) (miss : ¬ F.adj c q) (dt : D y t) (qt : F.adj q t)
    {v : V} (dv : D x v) : ¬ F.adj v t := by
  intro vt
  obtain ⟨i,j,wi,ri,it,_,_⟩ := b.mask dt
  have no (s) (st : F.adj s t) : ¬ F.adj v s :=
    fun h => b.family.tf v s t ⟨h,st,F.symm vt⟩
  have eq := b.collision dt wi rq.1 (fun z => rq.2.2 (z ▸ ri))
    (fun z => b.family.tf i q t ⟨z,qt,F.symm it⟩)
    (b.onlyHit (.inl wi) dt it) (b.onlyHit (.inl rq.1) dt qt) dc dv
    (fun u du _ => e u du) (b.onlyHit (.inr dv) dt vt)
    (fun z => b.family.tf c r i ⟨cr,ri,F.symm z⟩) miss (no _ it) (no _ qt)
  exact e t dt (eq.symm ▸ vt)

theorem enough : ∃ c, D x c ∧ free F (D y) c ∧ ¬ F.adj c r := by
  obtain ⟨i,di,fi⟩ := b.emptyC
  by_cases ir : F.adj i r
  · obtain ⟨j,rj,miss⟩ := b.gap i
    obtain ⟨k,dk,jk⟩ := b.assigned rj.1 rj.2.1
    obtain ⟨v,dv,ne,onlyK⟩ := b.extraC di dk
    have ff : free F (D y) v := by
      intro l dl e
      by_cases eq : l = k
      · exact b.missedLabel di fi ir rj miss dk jk dv (eq ▸ e)
      · exact onlyK l dl eq e
    have bound : into F (D x) r ≤ 1 := by
      have ch := charge b.family r
      rw [b.ten,b.d] at ch
      have l := costSum (I := fun j => j = x) (A := A)
        (f := fun j => max 0 ((into F (D j) r : Int) - 1))
        (fun _ h => h.symm ▸ b.quad) (fun _ _ => by omega)
        (max 0 ((into F (D x) r : Int) - 1)) (by intro j h; subst j; exact Int.le_refl _)
      rw [count_singleton] at l
      omega
    exact ⟨v,dv,ff,fun vr => ne (one (A := fun j => D x j ∧ F.adj r j) bound
      ⟨dv,F.symm vr⟩ ⟨di,F.symm ir⟩)⟩
  exact ⟨i,di,fi,ir⟩

theorem blocks (dc : D x c) (fc : free F (D y) c) (cr : ¬ F.adj c r)
    (rq : remote F W r q) (miss : ¬ F.adj c q) (dt : D y t) (qt : F.adj q t)
    {v} (dv : D x v) (vc : v ≠ c) (vr : ¬ F.adj v r) : ¬ only F (D y) t v := by
  intro ov
  apply vc
  apply b.collision dt b.wr rq.1 (Ne.symm rq.2.1) rq.2.2
    (fun i h _ e => b.miss i h (F.symm e)) (b.onlyHit (.inl rq.1) dt qt)
    dv dc ov (fun i h _ => fc i h) vr _ cr miss
  intro vq
  by_cases hit : F.adj v t
  · exact b.family.tf v q t ⟨vq,qt,F.symm hit⟩
  · have fv : free F (D y) v := fun j h e => by
      by_cases z : j = t
      · exact hit (z ▸ e)
      · exact ov j h z e
    let S := fun i => i = c ∨ i = v ∨ i = r
    have up := (b.extend S (D y) (by
      rintro _ (h|h|h)
      · exact .inr (h.symm ▸ dc)
      · exact .inr (h.symm ▸ dv)
      · exact .inl (h.symm ▸ b.wr)) (by
      rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl)
      · exact F.loopless _
      · exact b.family.ind _ b.quad _ _ dc dv
      · exact cr
      · exact b.family.ind _ b.quad _ _ dv dc
      · exact F.loopless _
      · exact vr
      · exact fun e => cr (F.symm e)
      · exact fun e => vr (F.symm e)
      · exact F.loopless _) (fun _ h => h) (by
      rintro _ _ (rfl|rfl|rfl) h
      · exact fc _ h
      · exact fv _ h
      · exact fun e => b.miss _ h (F.symm e))).1
    have lo := count_disjoint_le (S := fun i => i = c) (T := fun i => i = v)
      (U := fun i => i = c ∨ i = v) (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ a d => vc (d.symm.trans a))
    rw [count_singleton,count_singleton] at lo
    have high := count_lt (S := fun i => i = c ∨ i = v) (T := S)
      (fun _ h => h.imp_right (fun z => .inl z)) (v := r) (.inr (.inr rfl))
      (fun h => b.family.dis _ _ b.quad
        (h.elim (fun z => z.symm ▸ dc) (fun z => z.symm ▸ dv)) b.wr)
    rw [b.t] at up
    omega


theorem occupied (dc : D x c) (fc : free F (D y) c) (cr : ¬ F.adj c r)
    (rq : remote F W r q) (miss : ¬ F.adj c q) (dt : D y t) (qt : F.adj q t)
    {j} (dj : D y j) (jt : j ≠ t) :
    ∃ v, D x v ∧ v ≠ c ∧ ¬ F.adj v r ∧ F.adj v j := by
  apply Classical.byContradiction
  intro no
  let R := fun v => D x v ∧ F.adj r v
  have bound : count R ≤ 1 := by
    have ch := charge b.family r
    rw [b.ten,b.d] at ch
    have l := costSum (I := fun i => i = x) (A := A)
      (f := fun i => max 0 ((into F (D i) r : Int) - 1))
      (fun _ h => h.symm ▸ b.quad) (fun _ _ => by omega)
      (max 0 ((into F (D x) r : Int) - 1)) (by intro i h; subst i; exact Int.le_refl _)
    rw [count_singleton] at l
    change into F (D x) r ≤ 1
    omega
  let U := fun v => D x v ∧ v ≠ c ∧ ¬ F.adj v r
  have cover := count_cover_le (U := fun v => D x v ∧ v ≠ c) (S := R) (T := U)
    (fun v h => (Classical.em (F.adj v r)).imp
      (fun z => ⟨h.1,F.symm z⟩) (fun z => ⟨h.1,h.2,z⟩))
  let B := fun i => (D y i ∧ i ≠ t) ∧ i ≠ j
  have n : count B ≤ 1 := by
    have m := Rows.more (S := fun i => D y i ∧ i ≠ t) (x := j) ⟨dj,jt⟩
    change count B + 1 = _ at m
    have h := Rows.more dt
    rw [b.t,← m] at h
    omega
  have pickB (v) (h : U v) : ∃ k, B k ∧ F.adj v k := by
    apply Classical.byContradiction
    intro none
    apply b.blocks dc fc cr rq miss dt qt h.1 h.2.1 h.2.2
    intro k hk kt e
    exact none ⟨k,⟨⟨hk,kt⟩,fun eq => no ⟨v,h.1,h.2.1,h.2.2,eq ▸ e⟩⟩,e⟩
  have up : count U ≤ 1 := by
    by_cases ex : ∃ i, U i
    · obtain ⟨i,hi⟩ := ex
      obtain ⟨k,hk,e⟩ := pickB i hi
      rw [← count_singleton i]
      apply count_mono
      intro u hu
      obtain ⟨k',hk',e'⟩ := pickB u hu
      exact b.uniqueC hk.1.1 hu.1 hi.1 ((one n hk' hk) ▸ e') e
    · rw [count_empty (fun i h => ex ⟨i,h⟩)]
      decide
  have more : count (fun v => D x v ∧ v ≠ c) + 1 = count (D x) := Rows.more dc
  rw [b.q] at more
  omega

theorem impossible : False := by
  obtain ⟨i,di,fi,ir⟩ := b.enough
  obtain ⟨j,rj,ij⟩ := b.gap i
  obtain ⟨k,dk,jk⟩ := b.assigned rj.1 rj.2.1
  obtain ⟨p,_,wp,rp,pk,_⟩ := b.mask dk
  have occ {l : V} (dl : D y l) (lk : l ≠ k) := b.occupied di fi ir rj ij dk jk dl lk
  have ip : ¬ F.adj i p := by
    intro e
    obtain ⟨q,rq,pq⟩ := (centreEdges b.family b.ten b.seven b.wr b.d
      (Int.le_of_eq b.edges7)).2 p wp rp
    obtain ⟨l,dl,ql⟩ := b.assigned rq.1 rq.2.1
    have lk : l ≠ k := fun eq => b.family.tf p q k ⟨pq,eq ▸ ql,F.symm pk⟩
    obtain ⟨v,dv,vi,vr,vl⟩ := occ dl lk
    exact b.blocks di fi ir rq (fun g => b.family.tf i p q ⟨e,pq,F.symm g⟩) dl ql
      dv vi vr (b.onlyHit (.inr dv) dl vl)
  obtain ⟨v,dv,vi,ov⟩ := b.extraC di dk
  have vr : F.adj v r := Classical.byContradiction fun z => b.blocks di fi ir rj ij dk jk dv vi z ov
  have vp : ¬ F.adj v p := fun z => b.family.tf v r p ⟨vr,rp,F.symm z⟩
  have vj : F.adj v j := by
    apply Classical.byContradiction
    intro miss
    exact vi (b.collision dk wp rj.1 (fun z => rj.2.2 (z ▸ rp))
      (fun z => b.family.tf p j k ⟨z,jk,F.symm pk⟩)
      (b.onlyHit (.inl wp) dk pk) (b.onlyHit (.inl rj.1) dk jk) dv di ov
      (fun l h _ => fi l h) vp miss ip ij)
  have fv : free F (D y) v := by
    intro l h g
    by_cases eq : l = k
    · exact b.family.tf v j k ⟨vj,jk,F.symm (eq ▸ g)⟩
    · exact ov l h eq g
  obtain ⟨q,rq,vq⟩ := b.gap v
  obtain ⟨l,dl,ql⟩ := b.assigned rq.1 rq.2.1
  have lk : l ≠ k := by
    intro eq
    subst l
    have lo : into F W k ≤ 2 := Nat.le_of_eq (b.two dk)
    exact Rows.off2 lo wp rj.1 rq.1 (F.symm pk) (F.symm jk)
      (fun z => rj.2.2 (z ▸ rp)) (fun z => rq.2.2 (z ▸ rp))
      (fun z => vq (z ▸ vj)) (F.symm ql)
  obtain ⟨u,du,_,_,ul⟩ := occ dl lk
  exact b.missedLabel dv fv vr rq vq dl ql du ul

end ZeroPair

/-- Two fours already exclude four triples. -/
theorem excludeTwo7 : Excludes 10 7 3 [(2,6)] := by
  intro F A W D f a z i n mem shape
  simp at mem
  obtain ⟨rfl,rfl⟩ := mem
  obtain ⟨_,_,_,pair⟩ := reducePair f a z (by decide) shape
  exact pair.impossible

end Erdos151.Order67.Private41.TwoQuad
