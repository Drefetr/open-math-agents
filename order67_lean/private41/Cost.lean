import order67_lean.private41.Thirteen
import order67_lean.private41.Eighteen

/-! From an arbitrarily large private group violating the one-group
charge bound, extract exactly three positions with pairwise disjoint
neighbourhoods in W. No isomorphism or catalogue assumption is needed. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

structure MaskTriple (F : Host) (W T : Set67) (h : Nat) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  size : count T = 3
  dis : ∀ t, T t → ¬ W t
  ind : Independent F T
  unique : ∀ y, W y → into F T y ≤ 1
  base : ∀ S : Set67, (∀ y, S y → W y) → Independent F S → count S ≤ h
  single : ∀ S : Set67, (∀ y, S y → W y ∨ T y) → Independent F S → count S ≤ h + 1

def NoMaskTriple (h n : Nat) : Prop :=
  ∀ {F : Host} {W T : Set67}, MaskTriple F W T h → count W = n → False

variable {F : Host} {A W T B : Set67} {D : V → Set67}

private theorem cost_drop {y t : V} (hy : W y) (many : 1 < into F B y)
    (ht : B t) (e : F.adj y t) :
    cost F W (fun u => B u ∧ u ≠ t) + 1 ≤ cost F W B := by
  let C := fun u => B u ∧ u ≠ t
  have l := count_lt (S := fun u => C u ∧ F.adj y u)
    (T := fun u => B u ∧ F.adj y u) (fun _ h => ⟨h.1.1,h.2⟩) (v := t)
    ⟨ht,e⟩ (fun h => h.1.2 rfl)
  change into F C y < into F B y at l
  change cost F W C + 1 ≤ _
  have eq : (1 : Int) = Exterior41.total (fun i => keep (i = y) 1) := by
    rw [indicator,count_singleton]; rfl
  unfold cost over
  have point (i : V) : into F C i ≤ into F B i :=
    count_mono fun _ h => ⟨h.1.1,h.2⟩
  apply Int.le_trans (Int.add_le_add_left (Int.le_of_eq eq) _)
  rw [← total_add]
  apply total_le
  intro i
  by_cases hi : i = y
  · subst i
    simp [keep,hy]
    omega
  · have := point i
    by_cases wi : W i <;> simp [keep,wi,hi]
    omega

/-- Remove a member involved in a repeated contact. This costs one
position and saves at least one unit of charge. A minimum surviving set
therefore has no repeated contact at all. -/
theorem extract_masks (bad : 2 + cost F W B < (count B : Int)) :
    ∃ T : Set67, (∀ y, T y → B y) ∧ count T = 3 ∧ ∀ y, W y → into F T y ≤ 1 := by
  let eligible := fun C : Set67 => (∀ i, C i → B i) ∧ 2 + cost F W C < (count C : Int)
  obtain ⟨C,⟨sub,more⟩,least⟩ := minimise count eligible B ⟨fun _ h => h,bad⟩
  have large : 3 ≤ count C := by
    have := cost_nonneg F W C
    omega
  obtain ⟨T,t,sz⟩ := select large
  refine ⟨T,fun i h => sub i (t i h),sz,?_⟩
  intro y hy
  apply Nat.le_trans (show into F T y ≤ into F C y from
    count_mono fun i h => ⟨t i h.1,h.2⟩)
  apply Nat.le_of_not_lt
  intro many
  have hit : ∃ i, C i ∧ F.adj y i := by
    apply Classical.byContradiction
    intro no
    have eq : into F C y = 0 := count_empty fun i h => no ⟨i,h⟩
    omega
  obtain ⟨i,ci,yi⟩ := hit
  let E := fun j => C j ∧ j ≠ i
  have short : count E < count C :=
    count_lt (fun _ h => h.1) ci (fun h => h.2 rfl)
  have cover := count_cover_le (U := C) (S := fun j => j = i) (T := E)
    (fun j h => (Classical.em (j = i)).imp_right fun neq => ⟨h,neq⟩)
  rw [count_singleton] at cover
  have save : cost F W E + 1 ≤ cost F W C := cost_drop hy many ci yi
  exact least E ⟨fun j h => sub j h.1,by omega⟩ short

theorem familyCost {h n : Nat} (tests : NoMaskTriple h n)
    (f : Family F A W D) (a : count A + h = 13) (z : count W = n)
    (x : V) (ax : A x) : (count (D x) : Int) ≤ 2 + cost F W (D x) := by
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨T,sub,size,unique⟩ := extract_masks bad
  apply tests (F := F) (T := T) _ z
  refine ⟨f.tf,size,fun i hi => f.dis x i ax (sub i hi),
    fun i j hi hj => f.ind x ax i j (sub i hi) (sub j hj),unique,?_,?_⟩
  · intro S inc ind
    have := f.base S inc ind
    omega
  · intro S inc ind
    have bound := f.bound (fun i => i = x) (fun _ e => e.symm ▸ ax) S
      (fun i hi => (inc i hi).imp_right fun t => ⟨x,rfl,sub i t⟩) ind
    rw [count_singleton] at bound
    omega

theorem cost9 (tests : NoMaskTriple 4 12) (f : Family F A W D)
    (a : count A = 9) (z : count W = 12) (x : V) (ax : A x) :
    (count (D x) : Int) ≤ 2 + cost F W (D x) :=
  familyCost tests f (by omega) z x ax

theorem cost8 (tests : NoMaskTriple 5 17) (f : Family F A W D)
    (a : count A = 8) (z : count W = 17) (x : V) (ax : A x) :
    (count (D x) : Int) ≤ 2 + cost F W (D x) :=
  familyCost tests f (by omega) z x ax

namespace Rows
open Eighteen
variable {U : Set67} {x y z i j k a b c : V}

theorem more {S : Set67} (a : S x) :
    count (fun y => S y ∧ y ≠ x) + 1 = count S := by
  have l := count_disjoint_le (S := fun y => S y ∧ y ≠ x) (T := fun y => y = x)
    (U := S) (fun _ h => h.1) (fun _ e => e.symm ▸ a) (fun _ h => h.2)
  have h := count_cover_le (S := fun y => S y ∧ y ≠ x) (T := fun y => y = x)
    (U := S) (fun y h => (Classical.em (y = x)).symm.imp_left fun n => ⟨h,n⟩)
  rw [count_singleton] at l h
  omega

structure Three (T : Set67) (i j k : V) : Prop where
  ti : T i
  tj : T j
  tk : T k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  n : count T = 3

theorem trio (t : count T = 3) : ∃ i j k, Three T i j k := by
  obtain ⟨i,hi⟩ := pick (show 0 < count T by omega)
  have h1 := more hi
  obtain ⟨j,hj⟩ := pick (show 0 < count (fun y => T y ∧ y ≠ i) by omega)
  have h2 := more (x := j) (S := fun v => T v ∧ v ≠ i) hj
  rw [← h1, ← h2] at t
  obtain ⟨k,hk⟩ := pick (show 0 < count (fun y => (T y ∧ y ≠ i) ∧ y ≠ j) by omega)
  rw [h2, h1] at t
  exact ⟨i,j,k,hi,hj.1,hk.1.1,Ne.symm hj.2,Ne.symm hk.1.2,Ne.symm hk.2,t⟩

theorem Three.rest (p : Three T i j k) {l : V} (h : T l) (ni : l ≠ i) (nj : l ≠ j) :
    l = k := by
  have r := more p.ti
  have s := more (x := j) (S := fun v => T v ∧ v ≠ i) ⟨p.tj,Ne.symm p.ij⟩
  have e := p.n
  rw [← r,← s] at e
  exact one (A := fun v => (T v ∧ v ≠ i) ∧ v ≠ j) (Nat.le_of_eq (Nat.succ.inj (Nat.succ.inj e)))
    ⟨⟨h,ni⟩,nj⟩ ⟨⟨p.tk,Ne.symm p.ik⟩,Ne.symm p.jk⟩

theorem Three.sum (p : Three T i j k) (g : V → Int) :
    over T g = g i + g j + g k := by
  have h (u : V) : Exterior41.total (fun v => keep (v = u) (g u)) = g u := by
    rw [total_keep,count_singleton]
    simp
  rw [← h i,← h j,← h k,← total_add,← total_add]
  apply total_congr
  intro v
  by_cases a : v = i
  · subst v
    simp [keep,p.ti,p.ij,p.ik]
  by_cases b : v = j
  · subst v
    simp [keep,p.tj,a,p.jk]
  by_cases c : T v
  · simp [keep,p.rest c a b,p.tk,Ne.symm p.ik,Ne.symm p.jk]
  · have d : v ≠ k := fun h => c (h.symm ▸ p.tk)
    simp [keep,c,a,b,d]

/-- For twelve positions the missed set is U. Its independence bound
is two. Each of the three disjoint masks can have at most three vertices.
The union of the masks with U recovers a graph of independence at most four.
The other eight indices of A are padding, accounting for the bound on U. -/
structure Board (F : Host) (A U T : Set67) (D : V → Set67) : Prop where
  fam : Family F A U D
  a : count A = 11
  sub : ∀ i, T i → A i
  n : count (zone U T D) = 12
  bound : ∀ S : Set67, (∀ y, S y → zone U T D y) → Independent F S → count S ≤ 4

variable (m : Board F A U T D)
include m

theorem Board.rows (p : Three T i j k) :
    count U + count (D i) + count (D j) + count (D k) = 12 := by
  have h := zoneCard m.fam m.sub
  rw [p.sum, m.n] at h
  omega

theorem Board.capacity (p : Three T i j k) (y : V) :
    into F U y + into F (D i) y + into F (D j) y + into F (D k) y ≤ 4 := by
  have h := m.fam.into_zone m.sub y
  rw [p.sum] at h
  have := degree_top m.fam.tf m.bound y
  omega

theorem Board.lim (ti : T i) : count (D i) ≤ 3 := by
  have := m.fam.size i (m.sub i ti)
  have := m.a
  omega

theorem Board.base (S : Set67) (s : ∀ y, S y → U y) (ind : Independent F S) :
    count S ≤ 2 := by
  have := m.fam.base S s ind
  have := m.a
  omega

theorem Board.full (ti : T i) (r : count (D i) = 3) (h : U a) :
    1 ≤ into F (D i) a := by
  have := m.a
  have b := saturatedExchange m.fam (m.sub i ti) (by omega)
    (S := fun y => y = a) (R := fun v => D i v ∧ F.adj a v) (fun _ e => e.symm ▸ h)
    (by rintro u v rfl rfl; exact F.loopless _)
    (fun u v eq hv e => ⟨hv,eq ▸ e⟩)
  rw [count_singleton] at b
  exact b

theorem Board.dbl (ti : T i) (r : count (D i) = 3) (l : 4 ≤ count U) :
    ∃ a, U a ∧ 2 ≤ into F (D i) a := by
  apply Classical.byContradiction
  intro no
  have := m.a
  have := saturatedSingles m.fam (m.sub i ti) (by omega)
  have := count_mono (S := U) (T := fun a => U a ∧ into F (D i) a ≤ 1)
    (fun a h => ⟨h,by have : ¬ 2 ≤ into F (D i) a := fun e => no ⟨a,h,e⟩; omega⟩)
  omega

omit m in
theorem every {S : Set67} (tf : ∀ i j k, ¬ Tri F i j k)
    (h : ∀ x y, S x → S y → x ≠ y → F.adj x y) : count S ≤ 2 :=
  w1 tf (fun P s ind => by
    by_cases l : 0 < count P
    · obtain ⟨x,hx⟩ := pick l
      rw [← count_singleton x]
      exact count_mono fun y hy => Classical.byContradiction fun e =>
        ind y x hy hx (h y x (s y hy) (s x hx) e)
    · omega)

/-- Two positions missing a size-two mask must be adjacent. Otherwise
they could be adjoined to it to give four independent positions. -/
theorem Board.missedPair (ti : T i) (r : count (D i) = 2)
    (ha : U a ∧ into F (D i) a = 0) (hb : U b ∧ into F (D i) b = 0)
    (ne : a ≠ b) : F.adj a b := by
  apply Classical.byContradiction
  intro non
  let S := fun y => y = a ∨ y = b
  have avoid (u v) (s : S u) (d : D i v) (e : F.adj u v) : False := by
    have h : into F (D i) u = 0 := s.elim (fun e => e.symm ▸ ha.2) (fun e => e.symm ▸ hb.2)
    have l : count (fun y => y = v) ≤ into F (D i) u :=
      count_mono fun _ eq => eq.symm ▸ (show D i v ∧ F.adj u v from ⟨d,e⟩)
    rw [count_singleton] at l
    omega
  have su : ∀ y, S y → U y := fun _ h => h.elim
    (fun e => e.symm ▸ ha.1) (fun e => e.symm ▸ hb.1)
  have ind : Independent F S := by
    rintro x y (rfl|rfl) (rfl|rfl)
    · exact F.loopless _
    · exact non
    · exact fun e => non (F.symm e)
    · exact F.loopless _
  let P := fun y => S y ∨ D i y
  have lo := count_disjoint_le (U := P) (S := S) (T := D i) (fun _ h => .inl h)
    (fun _ h => .inr h) (fun y s d => m.fam.dis i y (m.sub i ti) d (su y s))
  have hi := m.fam.bound (fun j => j = i) (fun _ e => e.symm ▸ m.sub i ti) P
    (fun y h => h.elim (fun s => .inl (su y s)) (fun d => .inr ⟨i,rfl,d⟩)) (by
      rintro u v (hu|hu) (hv|hv)
      · exact ind u v hu hv
      · exact avoid _ _ hu hv
      · exact fun e => avoid _ _ hv hu (F.symm e)
      · exact m.fam.ind i (m.sub i ti) u v hu hv)
  rw [count_singleton] at hi
  have hs := count_disjoint_le (S := fun v => v = a) (T := fun v => v = b)
    (U := S) (fun _ h => .inl h) (fun _ h => .inr h) (fun _ e f => ne (e.symm.trans f))
  rw [count_singleton,count_singleton] at hs
  have := m.a
  omega

theorem Board.two (ti : T i) (r : count (D i) = 2) :
    count (fun y => U y ∧ into F (D i) y = 0) ≤ 2 :=
  every m.fam.tf (fun _ _ => m.missedPair ti r)

/-- Distinct positions with a single neighbour each in a full mask
have different neighbours there. -/
theorem Board.noDouble (ti : T i) (r : count (D i) = 3)
    (ha : U a) (hb : U b) (ab : a ≠ b) (da : into F (D i) a ≤ 1)
    (db : into F (D i) b ≤ 1) (dx : D i x) (ax : F.adj a x) (bx : F.adj b x) :
    False := by
  have := m.a
  have s := saturatedExchange m.fam (m.sub i ti) (by omega)
    (S := fun y => y = a ∨ y = b) (R := fun v => v = x)
    (fun _ h => h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) (by
      rintro u v (rfl|rfl) (rfl|rfl)
      · exact F.loopless _
      · exact fun e => m.fam.tf _ _ _ ⟨e,bx,F.symm ax⟩
      · exact fun e => m.fam.tf _ _ _ ⟨e,ax,F.symm bx⟩
      · exact F.loopless _) (by
      rintro _ v (rfl|rfl) dv e
      · exact one (A := fun z => D i z ∧ F.adj _ z) da ⟨dv,e⟩ ⟨dx,ax⟩
      · exact one (A := fun z => D i z ∧ F.adj _ z) db ⟨dv,e⟩ ⟨dx,bx⟩)
  rw [count_singleton] at s
  exact ab (one s (.inl rfl) (.inr rfl))

theorem Board.hits (ti : T i) (r : count (D i) = 3) (h : U a) :
    ∃ x, D i x ∧ F.adj a x := pick (m.full ti r h)

theorem Board.notU (ti : T i) (ux : U a) (dx : D i x) : a ≠ x :=
  fun e => m.fam.dis i _ (m.sub i ti) dx (e ▸ ux)

theorem Board.diff (ti : T i) (tj : T j) (ij : i ≠ j) (dx : D i x) (dy : D j y) :
    x ≠ y := fun e => ij (m.fam.unique i j x (m.sub i ti) (m.sub j tj) dx (e.symm ▸ dy))

omit m in
theorem off {S : Set67} (d : into F S a ≤ 1) (hx : S x) (hy : S y)
    (e : F.adj a x) (xy : x ≠ y) : ¬ F.adj a y :=
  fun p => xy (one (A := fun z => S z ∧ F.adj a z) d ⟨hx,e⟩ ⟨hy,p⟩)

omit m in
theorem off2 {S : Set67} (d : into F S a ≤ 2) (hx : S x) (hy : S y) (hz : S z)
    (e : F.adj a x) (p : F.adj a y) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ F.adj a z := by
  intro q
  let R := fun i => S i ∧ F.adj a i
  have h := more (S := R) (x := x) ⟨hx,e⟩
  change count R ≤ 2 at d
  exact yz (one (A := fun i => R i ∧ i ≠ x) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq h) d))
    ⟨⟨hy,p⟩,Ne.symm xy⟩ ⟨⟨hz,q⟩,Ne.symm xz⟩)

omit m in
theorem noCommon (tf : ∀ i j k, ¬ Tri F i j k)
    (a : F.adj i x) (b : F.adj i y) : ¬ F.adj x y :=
  fun e => tf i x y ⟨a,e,F.symm b⟩

omit m in
theorem hitsThird {S : Set67}
    (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ P : Set67, (∀ y, P y → S y) → Independent F P → count P ≤ 2)
    (ha : S a) (hb : S b) (hc : S c) (hx : S x)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ax : a ≠ x) (bx : b ≠ x) (cx : c ≠ x)
    (m1 : ¬ F.adj a b) (m2 : ¬ F.adj a c) : F.adj a x := by
  have top := w1 tf (remote_bound bound ha)
  have s := more (S := remote F S a) (x := b) ⟨hb,Ne.symm ab,m1⟩
  apply Classical.byContradiction
  intro m3
  exact cx (one (A := fun y => remote F S a y ∧ y ≠ b) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq s) top))
    ⟨⟨hc,Ne.symm ac,m2⟩,Ne.symm bc⟩ ⟨⟨hx,Ne.symm ax,m3⟩,Ne.symm bx⟩)

/-- After deleting two nonadjacent vertices and their neighbours the
independence bound drops to two. Four remaining vertices cannot have
four cyclic nonedges if there is also a fifth vertex. Indeed, each of
the four already has two nonneighbours, so all must see the fifth. -/
theorem Board.forbidden {p q s x' y' : V}
    (P : zone U T D p) (Q : zone U T D q) (pq : p ≠ q) (offpq : ¬ F.adj p q)
    (V0 : Set67) (dot : ∀ u, V0 u → zone U T D u ∧ p ≠ u ∧ q ≠ u ∧
      ¬ F.adj p u ∧ ¬ F.adj q u)
    (hs : V0 s) (hx : V0 x) (hx' : V0 x') (hy : V0 y) (hy' : V0 y')
    (dx : x ≠ x') (dy : y ≠ y') (dxy : x ≠ y) (dxy' : x ≠ y')
    (dx'y : x' ≠ y) (dx'y' : x' ≠ y')
    (sx : s ≠ x) (sx' : s ≠ x') (sy : s ≠ y) (sy' : s ≠ y')
    (nx : ¬ F.adj x x') (ny : ¬ F.adj y y') (nxy : ¬ F.adj x y)
    (nx'y' : ¬ F.adj x' y') : False := by
  have step := remote_bound (h := 3) m.bound P
  have step' := remote_bound (h := 2) step (x := q) ⟨Q,Ne.symm pq,offpq⟩
  have top (R : Set67) (s : ∀ i, R i → V0 i) (ind : Independent F R) : count R ≤ 2 :=
    step' R (fun i h => by
      obtain ⟨u,v,w,e,f⟩ := dot i (s i h)
      exact ⟨⟨u,Ne.symm v,e⟩,Ne.symm w,f⟩) ind
  have tf := m.fam.tf
  have xs := hitsThird tf top hx hx' hy hs dx dxy dx'y (Ne.symm sx)
    (Ne.symm sx') (Ne.symm sy) nx nxy
  have ys := hitsThird tf top hy hy' hx hs dy (Ne.symm dxy) (Ne.symm dxy')
    (Ne.symm sy) (Ne.symm sy') (Ne.symm sx) ny (fun e => nxy (F.symm e))
  have xs' := hitsThird tf top hx' hx hy' hs (Ne.symm dx) dx'y' dxy' (Ne.symm sx')
    (Ne.symm sx) (Ne.symm sy') (fun e => nx (F.symm e)) nx'y'
  have hi := degree_top tf top s
  exact off2 hi hx hy hx' (F.symm xs) (F.symm ys) dxy dx (Ne.symm dx'y) (F.symm xs')

omit m in
theorem meet_four {S : Set67}
    (tf : ∀ i j k, ¬ Tri F i j k)
    (bound : ∀ R : Set67, (∀ y, R y → S y) → Independent F R → count R ≤ 4)
    (hb : S b)
    (d : 4 ≤ into F S a) (non : ¬ F.adj a b) :
    ∃ x, S x ∧ F.adj a x ∧ F.adj b x := by
  apply Classical.byContradiction
  intro no
  let N := fun y => S y ∧ F.adj a y
  have hi := remote_bound (h := 3) bound hb N
    (fun i u => ⟨u.1,fun e => non (e ▸ u.2),fun t => no ⟨i,u.1,u.2,t⟩⟩)
    (fun i j u v => noCommon tf u.2 v.2)
  exact Nat.not_lt_of_ge hi d

/-- When U consists of an edge ab and an isolated vertex c, each endpoint
meets all three masks exactly once. Vertex c can only meet one of them
twice. In that mask let q be the common contact of a and c. Removing b
and q along with their neighbours leaves the four cyclic nonedges
from the other two masks and a fifth vertex from the first mask. -/
theorem Board.wide (p : Three T i j k)
    (hi : count (D i) = 3) (hj : count (D j) = 3) (hk : count (D k) = 3)
    (ha : U a) (hb : U b) (hc : U c) (ab : F.adj a b)
    (ac : a ≠ c) (bc : b ≠ c) (nai : ¬ F.adj a c) (nbi : ¬ F.adj b c)
    (cd : 2 ≤ into F (D i) c) : False := by
  have tf := m.fam.tf
  have sing (v u) (hv : U v) (hu : U u) (e : F.adj v u) :
      into F U v = 1 ∧ into F (D i) v = 1 ∧ into F (D j) v = 1 ∧ into F (D k) v = 1 := by
    have pos : count (fun t => t = u) ≤ into F U v :=
      count_mono fun _ eq => eq.symm ▸ (show U u ∧ F.adj v u from ⟨hu,e⟩)
    rw [count_singleton] at pos
    have := m.capacity p v
    have := m.full p.ti hi hv
    have := m.full p.tj hj hv
    have := m.full p.tk hk hv
    omega
  obtain ⟨_,_,aj,ak⟩ := sing a b ha hb ab
  obtain ⟨_,bi,bj,bk⟩ := sing b a hb ha (F.symm ab)
  have := m.capacity p c
  have := m.full p.tj hj hc
  have := m.full p.tk hk hc
  have cj : into F (D j) c ≤ 1 := by omega
  have ck : into F (D k) c ≤ 1 := by omega
  have common (v u) (hv : U v) (hu : U u) (e : F.adj v u) (vc : v ≠ c)
      (nv : ¬ F.adj v c) (nu : ¬ F.adj u c) :
      ∃ x, D i x ∧ F.adj v x ∧ F.adj c x := by
    obtain ⟨dv,vi,vj,vk⟩ := sing v u hv hu e
    have dg := m.fam.into_zone m.sub v
    rw [p.sum] at dg
    obtain ⟨x,hx,vx,cx⟩ := meet_four tf m.bound (a := v) (b := c)
      (.inl hc) (by omega) nv
    rcases hx with ux|⟨l,tl,lx⟩
    · have eq := one (A := fun y => U y ∧ F.adj v y)
        (Nat.le_of_eq dv) ⟨ux,vx⟩ ⟨hu,e⟩
      exact (nu (F.symm (eq ▸ cx))).elim
    · by_cases li : l = i
      · exact ⟨x,li ▸ lx,vx,cx⟩
      by_cases lj : l = j
      · exact (m.noDouble p.tj hj hv hc vc (Nat.le_of_eq vj) cj (lj ▸ lx) vx cx).elim
      exact (m.noDouble p.tk hk hv hc vc (Nat.le_of_eq vk) ck
        (p.rest tl li lj ▸ lx) vx cx).elim
  obtain ⟨q,dq,aq,cq⟩ := common a b ha hb ab ac nai nbi
  obtain ⟨r,dr,br,_⟩ := common b a hb ha (F.symm ab) bc nbi nai
  have qr : q ≠ r := fun eq => noCommon tf ab aq (eq.symm ▸ br)
  have av := more dq
  have bv := more (S := fun v => D i v ∧ v ≠ q) (x := r) ⟨dr,Ne.symm qr⟩
  rw [← av,← bv] at hi
  obtain ⟨s,⟨ds,sq⟩,sr⟩ := pick
    (show 0 < count (fun v => (D i v ∧ v ≠ q) ∧ v ≠ r) by omega)
  let V0 := fun u => zone U T D u ∧ b ≠ u ∧ q ≠ u ∧ ¬ F.adj b u ∧ ¬ F.adj q u
  have sv : V0 s :=
    ⟨.inr ⟨i,p.ti,ds⟩,m.notU p.ti hb ds,Ne.symm sq,
      off (Nat.le_of_eq bi) dr ds br (Ne.symm sr),m.fam.ind i (m.sub i p.ti) q s dq ds⟩
  have light (l) (tl : T l) (il : i ≠ l) (hl : count (D l) = 3)
      (dl : into F (D l) c ≤ 1) (bl : into F (D l) b = 1) :
      ∃ x y, D l x ∧ D l y ∧ F.adj a x ∧ F.adj c y ∧ V0 x ∧ V0 y ∧ x ≠ y := by
    obtain ⟨x,dx,ax⟩ := m.hits tl hl ha
    obtain ⟨y,dy,cy⟩ := m.hits tl hl hc
    have xy : x ≠ y := by
      intro eq
      have al : into F (D l) a = 1 := by
        by_cases h : l = j
        · exact h.symm ▸ aj
        exact (p.rest tl (Ne.symm il) h).symm ▸ ak
      exact m.noDouble tl hl ha hc ac (Nat.le_of_eq al) dl dx ax (eq.symm ▸ cy)
    exact ⟨x,y,dx,dy,ax,cy,
      ⟨.inr ⟨l,tl,dx⟩,m.notU tl hb dx,m.diff p.ti tl il dq dx,
        noCommon tf ab ax,noCommon tf aq ax⟩,
      ⟨.inr ⟨l,tl,dy⟩,m.notU tl hb dy,m.diff p.ti tl il dq dy,
        fun by' => m.noDouble tl hl hb hc bc (Nat.le_of_eq bl) dl dy by' cy,
        noCommon tf cq cy⟩,xy⟩
  obtain ⟨x,x',dx,dx',ax,cx',vx,vx',xx'⟩ := light j p.tj p.ij hj cj bj
  obtain ⟨y,y',dy,dy',ay,cy',vy,vy',yy'⟩ := light k p.tk p.ik hk ck bk
  exact m.forbidden (.inl hb) (.inr ⟨i,p.ti,dq⟩) (m.notU p.ti hb dq) (noCommon tf ab aq)
    V0 (fun _ h => h) sv vx vx' vy vy' xx' yy'
    (m.diff p.tj p.tk p.jk dx dy) (m.diff p.tj p.tk p.jk dx dy')
    (m.diff p.tj p.tk p.jk dx' dy) (m.diff p.tj p.tk p.jk dx' dy')
    (m.diff p.ti p.tj p.ij ds dx) (m.diff p.ti p.tj p.ij ds dx')
    (m.diff p.ti p.tk p.ik ds dy) (m.diff p.ti p.tk p.ik ds dy')
    (m.fam.ind j (m.sub j p.tj) x x' dx dx') (m.fam.ind k (m.sub k p.tk) y y' dy dy')
    (noCommon tf ax ay) (noCommon tf cx' cy')

omit m in
theorem Three.rotate (p : Three T i j k) : Three T j k i :=
  ⟨p.tj,p.tk,p.ti,p.jk,Ne.symm p.ij,Ne.symm p.ik,p.n⟩

theorem Board.three (p : Three T i j k) (u : count U = 3) : False := by
  have := m.rows p
  have := m.lim p.ti
  have := m.lim p.tj
  have := m.lim p.tk
  have hi : count (D i) = 3 := by omega
  have hj : count (D j) = 3 := by omega
  have hk : count (D k) = 3 := by omega
  have edge : ∃ a b, U a ∧ U b ∧ F.adj a b := by
    apply Classical.byContradiction
    intro no
    have := m.base U (fun _ h => h) (fun x y h k e => no ⟨x,y,h,k,e⟩)
    omega
  obtain ⟨a,b,ha,hb,ab⟩ := edge
  have av := more ha
  have ne : a ≠ b := fun e => F.loopless b (e ▸ ab)
  have bv := more (S := fun y => U y ∧ y ≠ a) (x := b) ⟨hb,Ne.symm ne⟩
  rw [← av,← bv] at u
  obtain ⟨c,⟨hc,ca⟩,cb⟩ := pick
    (show 0 < count (fun v => (U v ∧ v ≠ a) ∧ v ≠ b) by omega)
  have sing (v) (hv : U v) : into F U v ≤ 1 := by
    have := m.capacity p v
    have := m.full p.ti hi hv
    have := m.full p.tj hj hv
    have := m.full p.tk hk hv
    omega
  have na := off (sing a ha) hb hc ab (Ne.symm cb)
  have nb := off (sing b hb) ha hc (F.symm ab) (Ne.symm ca)
  have many : 4 ≤ into F (zone U T D) a := by
    have pos : count (fun t => t = b) ≤ into F U a :=
      count_mono fun _ eq => eq.symm ▸ (show U b ∧ F.adj a b from ⟨hb,ab⟩)
    rw [count_singleton] at pos
    have dg := m.fam.into_zone m.sub a
    rw [p.sum] at dg
    have := m.full p.ti hi ha
    have := m.full p.tj hj ha
    have := m.full p.tk hk ha
    omega
  obtain ⟨x,wx,ax,cx⟩ := meet_four m.fam.tf m.bound (a := a) (b := c) (.inl hc) many na
  rcases wx with ux|⟨l,tl,lx⟩
  · have eq := one (A := fun y => U y ∧ F.adj a y) (sing a ha) ⟨ux,ax⟩ ⟨hb,ab⟩
    exact nb (F.symm (eq ▸ cx))
  have dbl (l) (tl : T l) (hl : count (D l) = 3) (dx : D l x) : 2 ≤ into F (D l) c := by
    have := m.capacity p a
    have := m.full p.ti hi ha
    have := m.full p.tj hj ha
    have := m.full p.tk hk ha
    have pos : count (fun t => t = b) ≤ into F U a :=
      count_mono fun _ eq => eq.symm ▸ (show U b ∧ F.adj a b from ⟨hb,ab⟩)
    rw [count_singleton] at pos
    have al : into F (D l) a ≤ 1 := by
      by_cases e : l = i
      · subst l; omega
      by_cases g : l = j
      · subst l; omega
      rw [p.rest tl e g]
      omega
    apply Nat.le_of_not_lt
    intro small
    exact m.noDouble tl hl ha hc (Ne.symm ca) al (by omega) dx ax cx
  by_cases ei : l = i
  · subst l
    exact m.wide p hi hj hk ha hb hc ab (Ne.symm ca) (Ne.symm cb) na nb (dbl i tl hi lx)
  by_cases ej : l = j
  · subst l
    exact m.wide p.rotate hj hk hi ha hb hc ab (Ne.symm ca) (Ne.symm cb) na nb (dbl j tl hj lx)
  exact m.wide p.rotate.rotate hk hi hj ha hb hc ab (Ne.symm ca) (Ne.symm cb) na nb
    (dbl k p.tk hk (p.rest tl ei ej ▸ lx))

/-- At least four missed vertices require 3r−4 incidences with an r-mask.
For five missed vertices the sharper 4r−5 works. A full mask contributes
at least twice the order of U minus three, by the singleton injection. -/
theorem Board.lower (ti : T i) (l : 4 ≤ count U) {b : Int}
    (bl : b = 3 ∨ (b = 4 ∧ count U = 5)) :
    b * (count (D i) : Int) - b - 1 ≤ over U (fun y => (into F (D i) y : Int)) := by
  have lo := m.lim ti
  by_cases full : count (D i) = 3
  · have := m.a
    have sat := saturatedCost m.fam (m.sub i ti) (by omega)
    have h : (count U : Int) + cost F U (D i) ≤
        over U (fun y => (into F (D i) y : Int)) := by
      unfold cost over
      rw [← indicator,← total_add]
      apply total_le
      intro y
      by_cases uy : U y
      · have := m.full ti full uy
        simp [keep,uy]
        omega
      · simp [keep,uy]
    rcases bl with rfl|⟨rfl,_⟩ <;> omega
  by_cases two : count (D i) = 2
  · have h : (count U : Int) ≤ (count (fun y => U y ∧ into F (D i) y = 0) : Int) +
        over U (fun y => (into F (D i) y : Int)) := by
      unfold over
      rw [← indicator,← indicator,← total_add]
      apply total_le
      intro y
      by_cases hy : U y <;> simp [keep,hy]
      split <;> omega
    have := m.two ti two
    rcases bl with rfl|⟨rfl,_⟩ <;> omega
  have h : Exterior41.total (fun _ => 0) ≤ over U (fun y => (into F (D i) y : Int)) := by
    unfold over
    apply total_le
    intro y
    by_cases hy : U y <;> simp [keep,hy]
  rw [total_zero] at h
  rcases bl with rfl|⟨rfl,_⟩ <;> omega

/-- The five-vertex case exceeds the degree budget of the missed
vertices. At four vertices the budget is tight, forcing internal
degree one everywhere. -/
theorem Board.core (p : Three T i j k) :
    count U = 4 ∧ (∀ y, U y → into F U y = 1) := by
  have := m.lim p.ti
  have := m.lim p.tj
  have := m.lim p.tk
  have := m.rows p
  have := w2 m.fam.tf m.base
  have not3 : count U ≠ 3 := m.three p
  have l : 4 ≤ count U := by omega
  have i0 := m.lower p.ti l (.inl (rfl : (3:Int) = 3))
  have j0 := m.lower p.tj l (.inl (rfl : (3:Int) = 3))
  have k0 := m.lower p.tk l (.inl (rfl : (3:Int) = 3))
  let g := fun y => (into F U y : Int) + into F (D i) y + into F (D j) y + into F (D k) y
  have upper := sumCap (S := U) (f := g) (k := 4) (fun y _ => by
    have := m.capacity p y
    unfold g
    omega)
  have eq : over U g = over U (fun y => (into F U y : Int)) +
      over U (fun y => (into F (D i) y : Int)) +
      over U (fun y => (into F (D j) y : Int)) +
      over U (fun y => (into F (D k) y : Int)) := by
    unfold over
    rw [← total_add,← total_add,← total_add]
    apply total_congr
    intro y
    by_cases h : U y <;> simp [keep,h,g]
  have mn (y) (hy : U y) : (count U : Int) - 3 ≤ (into F U y : Int) := by
    have := degree2 m.fam.tf m.base hy
    omega
  have lo : (count U : Int) * ((count U : Int) - 3) ≤
      over U (fun y => (into F U y : Int)) := by
    rw [← total_keep]
    apply total_le
    intro y
    by_cases h : U y
    · simp only [keep,if_pos h]
      exact mn y h
    · simp [keep,h]
  have n : count U = 4 := by
    by_cases e : count U = 5
    · have i1 := m.lower p.ti l (.inr ⟨(rfl : (4:Int) = 4),e⟩)
      have j1 := m.lower p.tj l (.inr ⟨(rfl : (4:Int) = 4),e⟩)
      have k1 := m.lower p.tk l (.inr ⟨(rfl : (4:Int) = 4),e⟩)
      rw [e] at lo
      omega
    · omega
  refine ⟨n,?_⟩
  intro y h
  have exact' := tight (f := fun _ => (count U : Int) - 3)
    (g := fun y => (into F U y : Int)) mn (by
      change _ ≤ Exterior41.total _
      rw [total_keep,n]
      omega) y h
  omega

omit m in
structure Apart (F : Host) (x y : V) : Prop where
  ne : x ≠ y
  no : ¬ F.adj x y

/-- If all other pairs in a five-set are nonedges, the final edge is forced. -/
theorem Board.must {d e : V}
    (a0 : zone U T D a) (b0 : zone U T D b) (c0 : zone U T D c)
    (d0 : zone U T D d) (e0 : zone U T D e) (ab : Apart F a b)
    (ac : Apart F a c) (ad : Apart F a d) (ae : Apart F a e)
    (bc : Apart F b c) (bd : Apart F b d) (be : Apart F b e)
    (cd : Apart F c d) (ce : Apart F c e) (de : d ≠ e) : F.adj d e := by
  have r1 := remote_bound (h := 3) m.bound a0
  have r2 := remote_bound (h := 2) r1 (x := b) ⟨b0,Ne.symm ab.ne,ab.no⟩
  have r3 := remote_bound (h := 1) r2 (x := c)
    ⟨⟨c0,Ne.symm ac.ne,ac.no⟩,Ne.symm bc.ne,bc.no⟩
  apply Classical.byContradiction
  intro no
  have h := r3 (fun t => t = d ∨ t = e) (by
    rintro _ (rfl|rfl)
    · exact ⟨⟨⟨d0,Ne.symm ad.ne,ad.no⟩,Ne.symm bd.ne,bd.no⟩,Ne.symm cd.ne,cd.no⟩
    · exact ⟨⟨⟨e0,Ne.symm ae.ne,ae.no⟩,Ne.symm be.ne,be.no⟩,Ne.symm ce.ne,ce.no⟩)
    (by
      rintro _ _ (rfl|rfl) (rfl|rfl)
      · exact F.loopless _
      · exact no
      · exact fun e => no (F.symm e)
      · exact F.loopless _)
  exact de (one h (.inl rfl) (.inr rfl))

omit m in
theorem reaches {S : Set67} (sx : S x) (e : F.adj a x) : 1 ≤ into F S a := by
  rw [← count_singleton x]
  exact count_mono fun _ eq => eq.symm ▸ (show S x ∧ F.adj a x from ⟨sx,e⟩)

omit m in
theorem all_but {S : Set67} (n : count S = 3) (sx : S x) (sy : S y)
    (two : 2 ≤ into F S c) (off : ¬ F.adj c x) (xy : x ≠ y) : F.adj c y := by
  apply Classical.byContradiction
  intro no
  have h1 := more sx
  have h2 := more (x := y) (S := fun w => S w ∧ w ≠ x) ⟨sy,Ne.symm xy⟩
  rw [← h1,← h2] at n
  have hi : into F S c ≤ count (fun w => (S w ∧ w ≠ x) ∧ w ≠ y) :=
    count_mono fun _ h => ⟨⟨h.1,fun e => off (e ▸ h.2)⟩,fun e => no (e ▸ h.2)⟩
  omega

/-- The two full classes include one double incidence each. As each
missed position has exactly one internal neighbour, these doubles
come from different positions and neither position meets the last class. -/
theorem Board.four (p : Three T i j k)
    (hi : count (D i) = 3) (hj : count (D j) = 3) (hk : count (D k) = 2) : False := by
  obtain ⟨u,reg⟩ := m.core p
  obtain ⟨c,hc,dc⟩ := m.dbl p.ti hi (by omega)
  obtain ⟨d,hd,dd⟩ := m.dbl p.tj hj (by omega)
  have row (x) (h : U x) :
      1 ≤ into F (D i) x ∧ 1 ≤ into F (D j) x ∧
      into F (D i) x + into F (D j) x + into F (D k) x ≤ 3 := by
    have := m.capacity p x
    rw [reg x h] at this
    exact ⟨m.full p.ti hi h,m.full p.tj hj h,by omega⟩
  have rc := row c hc
  have rd := row d hd
  have cd : c ≠ d := by intro e; subst d; omega
  have nc : into F (D k) c = 0 := by omega
  have nd : into F (D k) d = 0 := by omega
  let L := fun v => U v ∧ into F (D k) v = 0
  have lo : count L ≤ 2 := m.two p.tk hk
  have lc : L c := ⟨hc,nc⟩
  have ld : L d := ⟨hd,nd⟩
  have lim (x : V) (hx : U x) (xc : x ≠ c) (xd : x ≠ d) :
      ∃ z, D k z ∧ F.adj x z := by
    have pos : 0 < into F (D k) x := by
      have sz := more lc
      apply Nat.lt_of_not_ge
      intro no
      exact xd (one (A := fun v => L v ∧ v ≠ c) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq sz) lo))
        ⟨⟨hx,Nat.eq_zero_of_le_zero no⟩,xc⟩ ⟨ld,Ne.symm cd⟩)
    exact pick pos
  have edge : F.adj c d := m.missedPair p.tk hk lc ld cd
  have cutc := more hc
  have cutd := more (x := d) (S := fun v => U v ∧ v ≠ c) ⟨hd,Ne.symm cd⟩
  rw [← cutc,← cutd] at u
  let R := fun v => (U v ∧ v ≠ c) ∧ v ≠ d
  have size : count R = 2 := Nat.succ.inj (Nat.succ.inj u)
  obtain ⟨a,ha'⟩ := pick (show 0 < count R by omega)
  have h0 := more ha'
  obtain ⟨b,hb',ba⟩ := pick (show 0 < count (fun v => R v ∧ v ≠ a) by omega)
  obtain ⟨⟨ha,ac⟩,ad⟩ := ha'
  obtain ⟨⟨hb,bc⟩,bd⟩ := hb'
  obtain ⟨z,dz,az⟩ := lim a ha ac ad
  obtain ⟨w,dw,bw⟩ := lim b hb bc bd
  have ab : F.adj a b := by
    obtain ⟨v,hv,av⟩ := pick (show 0 < into F U a by rw [reg _ ha]; decide)
    have vc : v ≠ c := fun e => off (Nat.le_of_eq (reg c hc)) hd ha edge (Ne.symm ad)
      (F.symm (e ▸ av))
    have vd : v ≠ d := fun e => off (Nat.le_of_eq (reg d hd)) hc ha (F.symm edge) (Ne.symm ac)
      (F.symm (e ▸ av))
    have va : v ≠ a := fun e => F.loopless a (e ▸ av)
    have eq := one (A := fun i => R i ∧ i ≠ a) (Nat.le_of_succ_le_succ (Nat.le_of_eq (h0.trans size)))
      ⟨⟨⟨hv,vc⟩,vd⟩,va⟩ ⟨⟨⟨hb,bc⟩,bd⟩,ba⟩
    exact eq ▸ av
  have ra := row a ha
  have rb := row b hb
  have := reaches dz az
  have := reaches dw bw
  have ai : into F (D i) a ≤ 1 := by omega
  have aj : into F (D j) a ≤ 1 := by omega
  have bi : into F (D i) b ≤ 1 := by omega
  have bj : into F (D j) b ≤ 1 := by omega
  have di : into F (D i) d ≤ 1 := by omega
  have cj : into F (D j) c ≤ 1 := by omega
  obtain ⟨x,dx,dx0⟩ := m.hits p.ti hi hd
  obtain ⟨y,dy,cy⟩ := m.hits p.tj hj hc
  obtain ⟨xa,dxa,axa⟩ := m.hits p.ti hi ha
  obtain ⟨ya,dya,aya⟩ := m.hits p.tj hj ha
  obtain ⟨xb,dxb,bxb⟩ := m.hits p.ti hi hb
  obtain ⟨yb,dyb,byb⟩ := m.hits p.tj hj hb
  have tf := m.fam.tf
  have xa0 : x ≠ xa := fun e => m.noDouble p.ti hi hd ha (Ne.symm ad) di ai dx dx0 (e.symm ▸ axa)
  have xb0 : x ≠ xb := fun e => m.noDouble p.ti hi hd hb (Ne.symm bd) di bi dx dx0 (e.symm ▸ bxb)
  have ya0 : y ≠ ya := fun e => m.noDouble p.tj hj hc ha (Ne.symm ac) cj aj dy cy (e.symm ▸ aya)
  have yb0 : y ≠ yb := fun e => m.noDouble p.tj hj hc hb (Ne.symm bc) cj bj dy cy (e.symm ▸ byb)
  have cx := noCommon tf (F.symm edge) dx0
  have dy0 := noCommon tf edge cy
  have c1 := all_but hi dx dxa dc cx xa0
  have c2 := all_but hi dx dxb dc cx xb0
  have d1 := all_but hj dy dya dd dy0 ya0
  have d2 := all_but hj dy dyb dd dy0 yb0
  have mx : zone U T D x := .inr ⟨i,p.ti,dx⟩
  have my : zone U T D y := .inr ⟨j,p.tj,dy⟩
  have mz : zone U T D z := .inr ⟨k,p.tk,dz⟩
  have I := m.fam.ind i (m.sub i p.ti)
  have J := m.fam.ind j (m.sub j p.tj)
  -- In the first mask x sees d and misses c. In the second mask
  -- y sees c and misses d. The last mask contains z seen by a.
  -- Three five-sets force all three edges among x, y and z.
  have xy := m.must (.inl ha) (.inr ⟨i,p.ti,dxb⟩) (.inr ⟨j,p.tj,dyb⟩) mx my
    ⟨m.notU p.ti ha dxb,noCommon tf (F.symm ab) bxb⟩
    ⟨m.notU p.tj ha dyb,noCommon tf (F.symm ab) byb⟩
    ⟨m.notU p.ti ha dx,off ai dxa dx axa (Ne.symm xa0)⟩
    ⟨m.notU p.tj ha dy,off aj dya dy aya (Ne.symm ya0)⟩
    ⟨m.diff p.ti p.tj p.ij dxb dyb,noCommon tf bxb byb⟩
    ⟨Ne.symm xb0,I xb x dxb dx⟩ ⟨m.diff p.ti p.tj p.ij dxb dy,noCommon tf c2 cy⟩
    ⟨Ne.symm (m.diff p.ti p.tj p.ij dx dyb),noCommon tf d2 dx0⟩
    ⟨Ne.symm yb0,J yb y dyb dy⟩ (m.diff p.ti p.tj p.ij dx dy)
  have nbc : Apart F b c := ⟨bc,off (Nat.le_of_eq (reg b hb)) ha hc (F.symm ab) ac⟩
  have nbd : Apart F b d := ⟨bd,off (Nat.le_of_eq (reg b hb)) ha hd (F.symm ab) ad⟩
  have nbz : Apart F b z := ⟨m.notU p.tk hb dz,noCommon tf ab az⟩
  have xz := m.must (.inl hb) (.inl hc) (.inr ⟨j,p.tj,dya⟩) mx mz nbc
    ⟨m.notU p.tj hb dya,noCommon tf ab aya⟩
    ⟨m.notU p.ti hb dx,off bi dxb dx bxb (Ne.symm xb0)⟩ nbz
    ⟨m.notU p.tj hc dya,off cj dy dya cy ya0⟩ ⟨m.notU p.ti hc dx,cx⟩
    ⟨m.notU p.tk hc dz,fun e => by have := reaches dz e; omega⟩
    ⟨Ne.symm (m.diff p.ti p.tj p.ij dx dya),noCommon tf d1 dx0⟩
    ⟨m.diff p.tj p.tk p.jk dya dz,noCommon tf aya az⟩ (m.diff p.ti p.tk p.ik dx dz)
  have yz := m.must (.inl hb) (.inl hd) (.inr ⟨i,p.ti,dxa⟩) my mz nbd
    ⟨m.notU p.ti hb dxa,noCommon tf ab axa⟩
    ⟨m.notU p.tj hb dy,off bj dyb dy byb (Ne.symm yb0)⟩ nbz
    ⟨m.notU p.ti hd dxa,off di dx dxa dx0 xa0⟩ ⟨m.notU p.tj hd dy,dy0⟩
    ⟨m.notU p.tk hd dz,fun e => by have := reaches dz e; omega⟩
    ⟨m.diff p.ti p.tj p.ij dxa dy,noCommon tf c1 cy⟩
    ⟨m.diff p.ti p.tk p.ik dxa dz,noCommon tf axa az⟩ (m.diff p.tj p.tk p.jk dy dz)
  exact tf x y z ⟨xy,yz,F.symm xz⟩

theorem Board.false_of_three (t : count T = 3) : False := by
  obtain ⟨i,j,k,p⟩ := trio t
  have := (m.core p).1
  have := m.rows p
  have := m.lim p.ti
  have := m.lim p.tj
  have := m.lim p.tk
  by_cases h : count (D k) = 2
  · exact m.four p (by omega) (by omega) h
  by_cases g : count (D i) = 2
  · exact m.four p.rotate (by omega) (by omega) g
  exact m.four p.rotate.rotate (by omega) (by omega) (by omega)

end Rows

/-- At twelve positions the only remaining one-group obstruction is
impossible. The three disjoint masks become a new three-group family
at the missed positions, with the same comparison throughout. -/
theorem noMask12 : NoMaskTriple 4 12 := by
  intro F W T t n
  obtain ⟨A,_,a⟩ := select (P := fun _ => True) (k := 9)
    (by rw [count_all]; decide)
  obtain ⟨x,ax⟩ := Eighteen.pick (show 0 < count A by omega)
  let D := fun i y => i = x ∧ T y
  -- Use one nonempty group indexed by x. Only the number of indices
  -- matters in the family inequalities, so any nine indices suffice.
  have f : Family F A W D := by
    refine ⟨t.tf,fun _ _ _ h => t.dis _ h.2,fun _ _ _ _ _ h p => h.1.trans p.1.symm,
      fun _ _ _ _ h p => t.ind _ _ h.2 p.2,?_,?_⟩
    · intro i _
      have l : count (D i) ≤ count T := count_mono fun _ h => h.2
      have := t.size
      omega
    intro I _ S sub free
    by_cases yes : I x
    · have l : count (fun y => y = x) ≤ count I := count_mono fun _ e => e.symm ▸ yes
      rw [count_singleton] at l
      have := t.single S (fun u h => (sub u h).imp_right fun ⟨_,_,p⟩ => p.2) free
      omega
    · have := t.base S (fun u h =>
        (sub u h).resolve_right fun ⟨_,s,p⟩ => yes (p.1 ▸ s)) free
      omega
  obtain ⟨B,inc,b,g⟩ := familyOnMisses (T := T) f a ax (fun _ h => ⟨rfl,h⟩) t.size t.unique
  have board : Rows.Board F B (missed F W T) T (tripleMasks F W T) := by
    refine ⟨g,b,inc,?_,?_⟩
    · rw [masksCover,n]
    · rw [masksCover]
      exact t.base
  exact board.false_of_three t.size

end Erdos151.Order67.Private41
