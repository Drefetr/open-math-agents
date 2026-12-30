import Transfer

namespace Erdos151.Closure127.Ambient
open Erdos151.Return78 Erdos151.JointRepair Erdos151.Closure127.Two

variable {V : Type} {G : Graph V} {r s t z b : V} {X : List V}

/-- A deletion containing both ends which permits simultaneous return
for every ambient-safe selection disjoint from it. -/
structure Valid (G : Graph V) (r s : V) (X : List V) : Prop where
  left : r ∈ X
  right : s ∈ X
  insert : ∀ A, (∀ x, A x → x ∉ X) → Safe G A →
    Safe G (fun x => pair r s x ∨ A x)

structure Minimum (G : Graph V) (r s : V) (X : List V) (n : Nat) : Prop extends
    Valid G r s X where
  nd : X.Nodup
  size : X.length = n
  least : ∀ Y : List V, Y.Nodup → Valid G r s Y → n ≤ Y.length

private theorem small (h : G.adj z b → MarkedIn G (fun _ => True) z b) :
    Safe G (pair z b) := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · rintro x y (rfl|rfl) (rfl|rfl) e
    · exact False.elim (G.loopless _ e)
    · exact h e
    · obtain ⟨_,w,hw,xw,yw⟩ := h (G.symm e)
      exact ⟨e,w,hw,yw,xw⟩
    · exact False.elim (G.loopless _ e)
  · rintro x y w (rfl|rfl) (rfl|rfl) (rfl|rfl) ⟨e,f,g⟩
    all_goals first | exact G.loopless _ e | exact G.loopless _ f | exact G.loopless _ g

theorem Valid.singleton (h : Valid G r s X) (hz : z ∉ X) :
    Safe G (fun x => pair r s x ∨ pair z z x) :=
  h.insert _ (by rintro _ (rfl|rfl) <;> exact hz)
    (small fun e => False.elim (G.loopless _ e))

theorem Valid.tip (h : Valid G r s X) (tri : Triangle G r s z) : z ∈ X :=
  Classical.byContradiction fun hz => (h.singleton hz).2.2 r s z
    (.inl (.inl rfl)) (.inl (.inr rfl)) (.inr (.inl rfl)) tri

theorem Valid.mark (h : Valid G r s X) (ht : pair r s t) (hz : z ∉ X)
    (e : G.adj t z) : MarkedIn G (fun _ => True) t z :=
  (h.singleton hz).2.1 _ _ (.inl ht) (.inr (.inl rfl)) e

/-- The edge bz has ambient witness t, even when all its witnesses are deleted. -/
theorem Valid.reciprocal (h : Valid G r s X) (ht : pair r s t) (hz : z ∉ X)
    (tri : Triangle G t b z) : b ∈ X := by
  apply Classical.byContradiction
  intro hb
  have ok := h.insert (pair b z) (by rintro _ (rfl|rfl); exact hb; exact hz)
    (small fun e => ⟨e,t,trivial,G.symm tri.1,G.symm tri.2.1⟩)
  exact ok.2.2 _ _ _ (.inl ht) (.inr (.inl rfl)) (.inr (.inr rfl)) tri

private theorem flip (h : Triangle G r s z) : Triangle G s r z :=
  ⟨G.symm h.1,h.2.2,h.2.1⟩

/-- Count the overlap without requiring a decidable equality on the host. -/
theorem overlap {J K W B : List V} (j : J.length = 9) (k : K.length = 9)
    (union : Enum (fun x => x ∈ J ∨ x ∈ K) W) (large : 15 ≤ W.length)
    (nd : B.Nodup) (both : ∀ x ∈ B, x ∈ J ∧ x ∈ K) : B.length ≤ 3 := by
  classical
  let L := W.filter fun x => decide (x ∉ K)
  have mem : ∀ x, x ∈ L ↔ (x ∈ J ∧ x ∉ K) := by
    intro x
    simp only [L,List.mem_filter,union.2,decide_eq_true_eq]
    grind
  have a : W.length ≤ (L ++ K).length := by
    apply union.1.length_le_of_subset
    intro x hx
    rw [List.mem_append,mem]
    have := (union.2 x).mp hx
    grind
  have clean : (L ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨union.1.sublist List.filter_sublist,nd,?_⟩
    rintro x hx _ hy rfl
    exact ((mem x).mp hx).2 (both _ hy).2
  have c : (L ++ B).length ≤ J.length := by
    apply clean.length_le_of_subset
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => ((mem x).mp h).1) (fun h => (both x h).1)
  rw [List.length_append] at a c
  omega


structure Cycle (V : Type) where
  a : V
  x : V
  u : V
  y : V
  v : V
  w : V
  l : V

def Cycle.left (q : Cycle V) : Arm V := ⟨q.y,q.l,q.v,q.w,q.u,q.y⟩
def Cycle.right (q : Cycle V) : Arm V := ⟨q.y,q.l,q.v,q.w,q.x,q.l⟩
def Cycle.all (q : Cycle V) := [q.x,q.u,q.y,q.v,q.w,q.l]
def ext (J K : List V) (z : V) := z ∉ J ∧ z ∉ K

/-- MixedRows §§1–2 after orienting the active cycle. Only the two
paid rows and witnesses outside them are needed for the frames. -/
structure Data (G : Graph V) (q : Cycle V) (J K : List V) : Prop where
  free : NoFour G (fun _ => True)
  distinct : q.all.Nodup
  hub : ∀ z ∈ q.all, G.adj q.a z
  yv : G.adj q.y q.v
  wl : G.adj q.w q.l
  uy : ∃ z, ext J K z ∧ Triangle G q.u q.y z
  xl : ∃ z, ext J K z ∧ Triangle G q.x q.l z
  vw : ∃ z, ext J K z ∧ Triangle G q.v q.w z
  j : Minimum G q.y q.v J 9
  k : Minimum G q.w q.l K 9
  union : ∃ W, Enum (fun x => x ∈ J ∨ x ∈ K) W ∧ 15 ≤ W.length

variable {q : Cycle V} {J K : List V}

theorem Data.hubSafe (d : Data G q J K) : Safe G (fun z => z ∈ q.all) := by
  refine ⟨fun _ _ => trivial,?_,?_⟩
  · exact fun x y hx hy e => ⟨e,q.a,trivial,G.symm (d.hub x hx),G.symm (d.hub y hy)⟩
  · rintro x y z hx hy hz ⟨e,f,g⟩
    exact d.free q.a x y z trivial trivial trivial trivial
      (d.hub x hx) (d.hub y hy) (d.hub z hz) e f g

theorem Data.members (d : Data G q J K) :
    q.u ∈ J ∧ q.x ∈ K ∧ q.w ∈ J ∧ q.v ∈ K := by
  obtain ⟨_,hu,tu⟩ := d.uy
  obtain ⟨_,hx,tx⟩ := d.xl
  obtain ⟨_,hv,tv⟩ := d.vw
  exact ⟨d.j.toValid.reciprocal (.inl rfl) hu.1 (flip tu),
    d.k.toValid.reciprocal (.inr rfl) hx.2 (flip tx),
    d.j.toValid.reciprocal (.inr rfl) hv.1 tv,
    d.k.toValid.reciprocal (.inl rfl) hv.2 (flip tv)⟩

theorem Data.intersection (d : Data G q J K) {i} (hi : i ∈ q.all)
    (ij : i ∈ J) (ik : i ∈ K) : i = q.v ∨ i = q.w := by
  have ha : ∀ z ∈ q.all, q.a ≠ z := fun z h e =>
    G.loopless z (e ▸ d.hub z h)
  have aj := d.j.toValid.tip (z := q.a) ⟨d.yv,G.symm (d.hub _ (by simp [Cycle.all])),
    G.symm (d.hub _ (by simp [Cycle.all]))⟩
  have ak := d.k.toValid.tip (z := q.a) ⟨d.wl,G.symm (d.hub _ (by simp [Cycle.all])),
    G.symm (d.hub _ (by simp [Cycle.all]))⟩
  obtain ⟨W,en,large⟩ := d.union
  obtain ⟨_,_,wj,vk⟩ := d.members
  have vj := d.j.right
  have wk := d.k.left
  apply Classical.byContradiction
  intro no
  have nd : [i,q.a,q.v,q.w].Nodup := by
    have ai := ha i hi
    have av := ha q.v (by simp [Cycle.all])
    have aw := ha q.w (by simp [Cycle.all])
    have distinct := d.distinct
    simp [Cycle.all] at distinct ⊢
    grind
  have h := overlap d.j.size d.k.size en large nd (by
    intro x hx
    simp at hx
    grind)
  simp at h

private theorem Data.paidClean (d : Data G q J K) (ht : paid q.left t)
    (hz : ext J K z) :
    (G.adj t z → MarkedIn G (fun _ => True) t z) ∧
    ∀ b, Triangle G t b z → b ∈ J ∨ b ∈ K := by
  have cases : pair q.y q.v t ∨ pair q.w q.l t := by
    simp [paid,base,Cycle.left,pair] at ht ⊢
    grind
  rcases cases with h|h
  · exact ⟨d.j.toValid.mark h hz.1,fun _ tri => .inl (d.j.toValid.reciprocal h hz.1 tri)⟩
  · exact ⟨d.k.toValid.mark h hz.2,fun _ tri => .inr (d.k.toValid.reciprocal h hz.2 tri)⟩

private theorem classify {i} (h : paid q.left i) :
    pair q.y q.v i ∨ pair q.w q.l i := by
  simp [paid,base,Cycle.left,pair] at h ⊢
  grind

private theorem Data.between (d : Data G q J K) (ht : pair q.y q.v t)
    (hb : pair q.w q.l b) (hz : ext J K z) (tri : Triangle G t b z) :
    t = q.v ∧ b = q.w := by
  have bj := d.j.toValid.reciprocal ht hz.1 tri
  have tk := d.k.toValid.reciprocal hb hz.2 (flip tri)
  have tj : t ∈ J := ht.elim (fun e => e ▸ d.j.left) (fun e => e ▸ d.j.right)
  have bk : b ∈ K := hb.elim (fun e => e ▸ d.k.left) (fun e => e ▸ d.k.right)
  have distinct := d.distinct
  simp [Cycle.all,pair] at ht hb distinct
  have ct := d.intersection (i := t) (by simp [Cycle.all]; grind) tj tk
  have cb := d.intersection (i := b) (by simp [Cycle.all]; grind) bj bk
  grind

theorem Data.crossing (d : Data G q J K) (ht : paid q.left t)
    (hb : paid q.left b) (hz : ext J K z) (tri : Triangle G t b z) :
    (t = q.w ∨ b = q.w) ∧ H G (ext J K) q.left z := by
  rcases classify ht with tj|tk <;> rcases classify hb with bj|bk
  · exact False.elim ((d.j.toValid.singleton hz.1).2.2 t b z
      (.inl tj) (.inl bj) (.inr (.inl rfl)) tri)
  · obtain ⟨rfl,rfl⟩ := d.between tj bk hz tri
    exact ⟨.inr rfl,hz,tri.2.1,tri.2.2⟩
  · obtain ⟨rfl,rfl⟩ := d.between bj tk hz (flip tri)
    exact ⟨.inl rfl,hz,tri.2.2,tri.2.1⟩
  · exact False.elim ((d.k.toValid.singleton hz.2).2.2 t b z
      (.inl tk) (.inl bk) (.inr (.inl rfl)) tri)

theorem Data.leftExtra (d : Data G q J K) (ht : paid q.left t)
    (hz : ext J K z) (tri : Triangle G q.u t z) : G.adj q.y z := by
  rcases classify ht with (rfl|rfl)|tk
  · exact tri.2.2
  · obtain ⟨_,_,e⟩ := d.uy
    exact False.elim (d.hubSafe.2.2 q.u q.y q.v (by simp [Cycle.all])
      (by simp [Cycle.all]) (by simp [Cycle.all]) ⟨e.1,tri.1,d.yv⟩)
  · have uk := d.k.toValid.reciprocal tk hz.2 (flip tri)
    have c := d.intersection (i := q.u) (by simp [Cycle.all]) d.members.1 uk
    have nd := d.distinct
    simp [Cycle.all] at nd
    grind

theorem Data.rightExtra (d : Data G q J K) (ht : paid q.left t)
    (hz : ext J K z) (tri : Triangle G q.x t z) : G.adj q.l z := by
  rcases classify ht with tj|(rfl|rfl)
  · have xj := d.j.toValid.reciprocal tj hz.1 (flip tri)
    have c := d.intersection (i := q.x) (by simp [Cycle.all]) xj d.members.2.1
    have nd := d.distinct
    simp [Cycle.all] at nd
    grind
  · obtain ⟨_,_,e⟩ := d.xl
    exact False.elim (d.hubSafe.2.2 q.x q.w q.l (by simp [Cycle.all])
      (by simp [Cycle.all]) (by simp [Cycle.all]) ⟨tri.1,e.1,d.wl⟩)
  · exact tri.2.2

private theorem Data.assemble (d : Data G q J K) {a c : V} (arm : a = q.u ∨ a = q.x)
    (extra : ∀ t z, paid q.left t → ext J K z → Triangle G a t z → G.adj c z) :
    Frame G (ext J K) ⟨q.y,q.l,q.v,q.w,a,c⟩ := by
  let p : Arm V := ⟨q.y,q.l,q.v,q.w,a,c⟩
  have sub : ∀ i, roots p i → i ∈ q.all := by
    simp [p,roots,paid,base,Cycle.all]
    grind
  obtain ⟨_,_,vw⟩ := d.vw
  refine ⟨d.free,vw.1,?_,?_,?_,fun _ _ ht hz => (d.paidClean ht hz).1,?_,
    fun _ _ _ ht hb hz tri => d.crossing ht hb hz tri,extra⟩
  · have nd := d.distinct
    simp [Cycle.all,base] at nd ⊢
    grind
  · intro i hi hz
    have mem := sub i hi
    obtain ⟨uj,xk,_,_⟩ := d.members
    have yj := d.j.left
    have vj := d.j.right
    have wk := d.k.left
    have lk := d.k.right
    simp [Cycle.all] at mem
    unfold ext at hz
    grind
  · exact ⟨fun _ _ => trivial,fun _ _ x y => d.hubSafe.2.1 _ _ (sub _ x) (sub _ y),
      fun _ _ _ x y z => d.hubSafe.2.2 _ _ _ (sub _ x) (sub _ y) (sub _ z)⟩
  · intro i x y hi hx hy tri
    exact ((d.paidClean hi hy).2 x tri).elim hx.1 hx.2

theorem frames (d : Data G q J K) :
    Frame G (ext J K) q.left ∧ Frame G (ext J K) q.right :=
  ⟨d.assemble (.inl rfl) (fun _ _ => d.leftExtra),
    d.assemble (.inr rfl) (fun _ _ => d.rightExtra)⟩


/-- The exceptional case uses the same D for both links. -/
def shore (G : Graph V) (q : Cycle V) (J K : List V) (z : V) :=
  ext J K z ∧ G.adj q.u z ∧ G.adj q.x z

structure Five (G : Graph V) (q : Cycle V) (I J K : List V) (p : V) : Prop where
  data : Data G q J K
  i : Minimum G q.u q.x I 10
  ux : G.adj q.u q.x
  uyOff : ∃ z, z ∉ I ∧ Triangle G q.u q.y z
  xlOff : ∃ z, z ∉ I ∧ Triangle G q.x q.l z
  outside : ext J K p
  up : G.adj q.u p
  bare : ¬ MarkedIn G (fun _ => True) q.u p
  four : ∃ L : List V, L.Nodup ∧ L.length = 4 ∧ ∀ z ∈ L, shore G q J K z

variable {I : List V} {p : V}

theorem Five.miss (h : Five G q I J K p) : ¬ G.adj q.x p :=
  fun e => h.bare ⟨h.up,q.x,trivial,h.ux,G.symm e⟩

theorem Five.saturate (h : Five G q I J K p) :
    Four (shore G q J K) ∧ ∀ z, ext J K z → z ∈ I → z = p ∨ shore G q J K z := by
  have d := h.data
  obtain ⟨L,nd,len,tips⟩ := h.four
  have np : p ∉ L := fun e => h.miss (tips _ e).2.2
  have pd : ∀ z ∈ p :: L, ext J K z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact h.outside
    · exact (tips z m).1
  let B := [q.a,q.u,q.x,q.y,q.l]
  have aj := d.j.toValid.tip (z := q.a) ⟨d.yv,G.symm (d.hub _ (by simp [Cycle.all])),
    G.symm (d.hub _ (by simp [Cycle.all]))⟩
  have out : ∀ z ∈ B, ¬ ext J K z := by
    intro z hz e
    obtain ⟨uj,xk,_,_⟩ := d.members
    have yj := d.j.left
    have lk := d.k.right
    simp [B] at hz
    unfold ext at e
    grind
  have bn : B.Nodup := by
    have ne : ∀ z ∈ q.all, q.a ≠ z := fun z hz e => G.loopless z (e ▸ d.hub z hz)
    have a := ne q.u (by simp [Cycle.all])
    have b := ne q.x (by simp [Cycle.all])
    have c := ne q.y (by simp [Cycle.all])
    have e := ne q.l (by simp [Cycle.all])
    have n := d.distinct
    simp [Cycle.all,B] at n ⊢
    grind
  have clean : (B ++ p :: L).Nodup := by
    refine List.nodup_append.mpr ⟨bn,List.nodup_cons.mpr ⟨np,nd⟩,?_⟩
    rintro z hz _ he rfl
    exact out z hz (pd z he)
  have tip : ∀ z, shore G q J K z → z ∈ I :=
    fun _ t => h.i.toValid.tip ⟨h.ux,t.2.1,t.2.2⟩
  have sub : B ++ p :: L ⊆ I := by
    have ai := h.i.toValid.tip (z := q.a) ⟨h.ux,G.symm (d.hub _ (by simp [Cycle.all])),
      G.symm (d.hub _ (by simp [Cycle.all]))⟩
    obtain ⟨_,dy,ty⟩ := h.uyOff
    obtain ⟨_,dl,tl⟩ := h.xlOff
    have yi := h.i.toValid.reciprocal (.inl rfl) dy ty
    have li := h.i.toValid.reciprocal (.inr rfl) dl tl
    have pi : p ∈ I := Classical.byContradiction fun off =>
      h.bare (h.i.toValid.mark (.inl rfl) off h.up)
    have ui := h.i.left
    have xi := h.i.right
    intro z hz
    simp [B] at hz
    have lt : z ∈ L → z ∈ I := fun m => tip _ (tips _ m)
    grind
  have cover : ∀ z, ext J K z → z ∈ I → z = p ∨ z ∈ L := by
    intro z dz iz
    apply Classical.byContradiction
    intro no
    have fresh : z ∉ B ++ p :: L := by
      exact fun m => (List.mem_append.mp m).elim (fun b => out _ b dz)
        (fun l => no (List.mem_cons.mp l))
    have le := (List.nodup_cons.mpr ⟨fresh,clean⟩).length_le_of_subset
      (show z :: (B ++ p :: L) ⊆ I from by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|m
        · exact iz
        · exact sub m)
    simp [B,len,h.i.size] at le
  refine ⟨⟨L,by omega,?_⟩,?_⟩
  · intro z hz
    exact (cover z hz.1 (tip z hz)).resolve_left (fun e => h.miss (e ▸ hz.2.2))
  · intro z dz iz
    exact (cover z dz iz).imp_right (tips z)

/-- Only the cover and the private part of I matter for the path argument.
The shore may have fewer than four vertices. -/
structure PathData (G : Graph V) (q : Cycle V) (I J K : List V) (p : V) : Prop where
  data : Data G q J K
  i : Minimum G q.u q.x I 10
  ux : G.adj q.u q.x
  up : G.adj q.u p
  bare : ¬ MarkedIn G (fun _ => True) q.u p
  miss : ¬ G.adj q.x p
  saturate : Four (shore G q J K) ∧ ∀ z, ext J K z → z ∈ I → z = p ∨ shore G q J K z

theorem Five.pathData (h : Five G q I J K p) : PathData G q I J K p :=
  ⟨h.data,h.i,h.ux,h.up,h.bare,h.miss,h.saturate⟩

theorem PathData.cross (h : PathData G q I J K p) (arm : pair q.u q.x r) :
    Cross (edge G (ext J K) r) (shore G q J K) := by
  have off : ∀ a b, edge G (ext J K) r a b → a ≠ p := by
    rintro a b ⟨ha,hb,e⟩ rfl
    rcases arm with rfl|rfl
    · exact h.bare ⟨h.up,b,trivial,hb.2,e⟩
    · exact h.miss ha.2
  intro x y e
  constructor
  · intro tx ty
    exact h.data.free q.u q.x x y trivial trivial trivial trivial h.ux
      tx.2.1 ty.2.1 tx.2.2 ty.2.2 e.2.2
  · intro ny
    have yi : y ∉ I := fun m => ny ((h.saturate.2 y e.2.1.1 m).resolve_left
      (off y x ⟨e.2.1,e.1,G.symm e.2.2⟩))
    have xi := h.i.toValid.reciprocal arm yi (b := x) ⟨e.1.2,e.2.1.2,e.2.2⟩
    exact (h.saturate.2 x e.1.1 xi).resolve_left (off x y e)


theorem Five.cross (h : Five G q I J K p) (arm : pair q.u q.x r) :
    Cross (edge G (ext J K) r) (shore G q J K) := h.pathData.cross arm

def Located (G : Graph V) (q : Cycle V) (I J K : List V) (r c : V) :=
  let old := fun z => ext J K z ∧ z ∉ I ∧ G.adj r z ∧ G.adj c z
  let tip := fun z => shore G q J K z ∧ ¬ (G.adj q.v z ∧ G.adj q.w z) ∧ G.adj c z
  ∃ a b xs, Alt (edge G (ext J K) r) (supported G (ext J K) r) b true a xs ∧
    xs.Nodup ∧ (xs.length - 1 = 3 ∨ xs.length - 1 = 5 ∨ xs.length - 1 = 7) ∧
    ((old a ∧ tip b) ∨ (old b ∧ tip a))

theorem PathData.locate (h : PathData G q I J K p) {c : V} (arm : pair q.u q.x r)
    (partner : pair q.y q.l c)
    (path : Short (forced G (ext J K) r c) (edge G (ext J K) r)
      (supported G (ext J K) r)) : Located G q I J K r c := by
  obtain ⟨a,b,xs,fa,fb,w,nd,len⟩ := path
  refine ⟨a,b,xs,w,nd,len,endpoints
    (Old := fun z => ext J K z ∧ z ∉ I ∧ G.adj r z ∧ G.adj c z)
    (Tip := fun z => shore G q J K z ∧ ¬ (G.adj q.v z ∧ G.adj q.w z) ∧ G.adj c z)
    (adapter G (ext J K) r c) (h.cross arm) ?_ fa fb w⟩
  intro x y f e
  have cx := incidentPartner G (ext J K) r f e
  have dx := e.1.1
  constructor
  · intro tx
    refine ⟨tx,?_,cx⟩
    rintro ⟨vx,wx⟩
    rcases partner with rfl|rfl
    · exact dx.1 (h.data.j.toValid.tip ⟨h.data.yv,cx,vx⟩)
    · exact dx.2 (h.data.k.toValid.tip ⟨h.data.wl,wx,cx⟩)
  · intro nx
    refine ⟨dx,?_,e.1.2,cx⟩
    intro ix
    have xp := (h.saturate.2 x dx ix).resolve_right nx
    subst x
    rcases arm with rfl|rfl
    · exact h.bare ⟨h.up,y,trivial,e.2.1.2,e.2.2⟩
    · exact h.miss e.1.2

theorem Five.locate (h : Five G q I J K p) {c : V} (arm : pair q.u q.x r)
    (partner : pair q.y q.l c)
    (path : Short (forced G (ext J K) r c) (edge G (ext J K) r)
      (supported G (ext J K) r)) : Located G q I J K r c :=
  h.pathData.locate arm partner path

theorem bothPaths (h : Five G q I J K p)
    {C : Nat} (bound : Cap G (fun _ => True) C) {l : List V} (d : Enum (ext J K) l)
    (M : Nat → Nat) (smaller : Comparison (C - 3) (M (C - 3)))
    (order : l.length + 15 = M C + 1) (gap : 13 ≤ M C - M (C - 3)) :
    Located G q I J K q.u q.y ∧ Located G q I J K q.x q.l := by
  obtain ⟨left,right⟩ := frames h.data
  obtain ⟨_,_,uy⟩ := h.data.uy
  obtain ⟨_,_,xl⟩ := h.data.xl
  exact ⟨h.locate (.inl rfl) (.inl rfl)
      (gap13 left bound d M smaller order gap (h.cross (.inl rfl)) h.saturate.1 uy.1),
    h.locate (.inr rfl) (.inr rfl)
      (gap13 right bound d M smaller order gap (h.cross (.inr rfl)) h.saturate.1 xl.1)⟩

#print axioms Valid.tip
#print axioms Valid.mark
#print axioms Valid.reciprocal
#print axioms overlap
#print axioms Data.hubSafe
#print axioms Data.members
#print axioms Data.intersection
#print axioms Data.crossing
#print axioms Data.leftExtra
#print axioms Data.rightExtra
#print axioms frames
#print axioms Five.saturate
#print axioms Five.cross
#print axioms Five.locate
#print axioms bothPaths
end Erdos151.Closure127.Ambient
