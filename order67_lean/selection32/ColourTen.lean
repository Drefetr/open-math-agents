import order67_lean.selection32.TenPivot
import order67_lean.selection32.Covering

/-! The final six-position list argument for the order-ten colouring.
Label the triangle opposite the pivot by the first three colours. At
each neighbour, list the admissible triangle labels. Give the fourth
colour freely to an independent class if a common triangle label can
be reserved for the pivot. A compressed split handles non-bipartite
links, leaving a path of four and two mutually independent positions. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Small
open WitnessCore (TriangleFreeOn)
open scoped Classical

namespace Palette
abbrev P := V → Fin 3 → Prop

def Accept (p : P) (x : V) (a : Fin 4) := a = 3 ∨ ∃ r, p x r ∧ a = r.castSucc

def Paintable (F : Host) (N : Set67) (p : P) : Prop :=
  ∃ (f : V → Fin 4) (m : Fin 4), (∀ x, N x → Accept p x (f x) ∧ f x ≠ m) ∧
    ∀ x y, N x → N y → F.adj x y → f x ≠ f y

structure Lists (F : Host) (N : Set67) (p : P) : Prop where
  some : ∀ x, N x → ∃ r, p x r
  edge : ∀ x y, N x → N y → F.adj x y → ∃ r s, p x r ∧ p y s ∧ r ≠ s

private theorem neq : ∀ r : Fin 3, r.castSucc ≠ 3 := by decide +kernel
private theorem diff {r s : Fin 3} (h : r ≠ s) : r.castSucc ≠ s.castSucc :=
  fun e => h (Fin.ext (congrArg (@Fin.val 4) e))
private theorem third : ∀ r s : Fin 3, ∃ t : Fin 3, r ≠ t ∧ s ≠ t := by decide +kernel
private theorem all : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c :=
  by decide +kernel

structure Path (F : Host) (N U : Set67) (i j x y : V) : Prop where
  hi : N i
  hj : N j
  hx : N x
  hy : N y
  ix : F.adj i x
  ij : F.adj i j
  jy : F.adj j y
  iy : ¬ F.adj i y
  jx : ¬ F.adj j x
  xy : ¬ F.adj x y
  ne : x ≠ y
  sub : ∀ t, U t → N t
  ind : Independent F U
  freei : ∀ t, U t → ¬ F.adj i t
  freej : ∀ t, U t → ¬ F.adj j t
  few : count U ≤ 2
  cover : ∀ t, N t → t = i ∨ t = j ∨ t = x ∨ t = y ∨ U t

variable {F : Host} {N U : Set67} {i j x y : V} {p : P}

theorem Path.rev (h : Path F N U i j x y) : Path F N U j i y x :=
  ⟨h.hj,h.hi,h.hy,h.hx,h.jy,F.symm h.ij,h.ix,h.jx,h.iy,
    fun e => h.xy (F.symm e),Ne.symm h.ne,h.sub,h.ind,h.freej,h.freei,h.few,
    fun t ht => by
      rcases h.cover t ht with a|b|c|d|e
      · exact .inr (.inl a)
      · exact .inl b
      · exact .inr (.inr (.inr (.inl c)))
      · exact .inr (.inr (.inl d))
      · exact .inr (.inr (.inr (.inr e)))⟩

theorem Path.make (h : Path F N U i j x y)
    (a b c d m : Fin 4) (ai : Accept p i a) (bj : Accept p j b)
    (cx : Accept p x c) (dy : Accept p y d)
    (am : a ≠ m) (bm : b ≠ m) (cm : c ≠ m) (dm : d ≠ m)
    (ac : a ≠ c) (ab : a ≠ b) (bd : b ≠ d)
    (tail : ∀ t, U t → ∃ r, Accept p t r ∧ r ≠ m ∧
      (F.adj x t → c ≠ r) ∧ (F.adj y t → d ≠ r)) : Paintable F N p := by
  let f := fun t => if t = i then a else if t = j then b else if t = x then c else if t = y then d
    else if ut : U t then Classical.choose (tail t ut) else m
  have fi : f i = a := by simp [f]
  have fj : f j = b := by simp [f,Ne.symm (ne_edge h.ij)]
  have xj : x ≠ j := fun e => h.xy (e.symm ▸ h.jy)
  have yi : y ≠ i := fun e => h.xy (e.symm ▸ F.symm h.ix)
  have fx : f x = c := by simp [f,Ne.symm (ne_edge h.ix),xj]
  have fy : f y = d := by simp [f,Ne.symm (ne_edge h.jy),yi,Ne.symm h.ne]
  have fu (t) (ut : U t) : Accept p t (f t) ∧ f t ≠ m ∧
      (F.adj x t → c ≠ f t) ∧ (F.adj y t → d ≠ f t) := by
    have ti : t ≠ i := fun e => h.freej t ut (e.symm ▸ F.symm h.ij)
    have tj : t ≠ j := fun e => h.freei t ut (e.symm ▸ h.ij)
    have tx : t ≠ x := fun e => h.freei t ut (e.symm ▸ h.ix)
    have ty : t ≠ y := fun e => h.freej t ut (e.symm ▸ h.jy)
    simpa only [f,ti,tj,tx,ty,ut,if_false,dif_pos] using Classical.choose_spec (tail t ut)
  refine ⟨f,m,?_,?_⟩
  · intro t ht
    rcases h.cover t ht with rfl|rfl|rfl|rfl|ut
    · rw [fi]; exact ⟨ai,am⟩
    · rw [fj]; exact ⟨bj,bm⟩
    · rw [fx]; exact ⟨cx,cm⟩
    · rw [fy]; exact ⟨dy,dm⟩
    · exact ⟨(fu t ut).1,(fu t ut).2.1⟩
  intro v w hv hw e
  rcases h.cover v hv with rfl|rfl|rfl|rfl|uv <;>
    rcases h.cover w hw with rfl|rfl|rfl|rfl|uw <;>
    first
      | exact (F.loopless _ e).elim
      | exact (h.iy e).elim
      | exact (h.iy (F.symm e)).elim
      | exact (h.jx e).elim
      | exact (h.jx (F.symm e)).elim
      | exact (h.xy e).elim
      | exact (h.xy (F.symm e)).elim
      | exact (h.freei _ uw e).elim
      | exact (h.freej _ uw e).elim
      | exact (h.freei _ uv (F.symm e)).elim
      | exact (h.freej _ uv (F.symm e)).elim
      | exact (h.ind _ _ uv uw e).elim
      | rw [fx]; exact (fu _ uw).2.2.1 e
      | rw [fy]; exact (fu _ uw).2.2.2 e
      | rw [fx]; exact Ne.symm ((fu _ uv).2.2.1 (F.symm e))
      | rw [fy]; exact Ne.symm ((fu _ uv).2.2.2 (F.symm e))
      | simp only [fi,fj,fx,fy]; solve
        | exact ac | exact ab | exact bd | exact Ne.symm ac | exact Ne.symm ab | exact Ne.symm bd

theorem Path.force (h : Path F N U i j x y) (no : ¬ Paintable F N p)
    {r s t : Fin 3} (ri : p i r) (sx : p x s) (ty : p y t) (rs : r ≠ s) :
    t ≠ r ∧ t ≠ s := by
  obtain ⟨m,rm,sm⟩ := third r s
  have tm : t = r ∨ t = s → t ≠ m :=
    fun e => e.elim (fun a => a.symm ▸ rm) (fun a => a.symm ▸ sm)
  have miss (e : t = r ∨ t = s) : False := by
    apply no
    refine h.make r.castSucc 3 s.castSucc t.castSucc m.castSucc
      (.inr ⟨r,ri,rfl⟩) (.inl rfl) (.inr ⟨s,sx,rfl⟩) (.inr ⟨t,ty,rfl⟩)
      (diff rm) (Ne.symm (neq _)) (diff sm) (diff (tm e))
      (diff rs) (neq _) (Ne.symm (neq _)) ?_
    exact fun _ _ => ⟨3,.inl rfl,Ne.symm (neq _),fun _ => neq _,fun _ => neq _⟩
  exact ⟨fun e => miss (.inl e),fun e => miss (.inr e)⟩

theorem Path.rigid (h : Path F N U i j x y) (ls : Lists F N p) (no : ¬ Paintable F N p)
    {a b c : Fin 3} (ax : p x a) (by' : p y b) (ac : a ≠ c) (bc : b ≠ c) :
    (∀ t, p y t → t = b) ∧ p i c ∧ ¬ p i b := by
  obtain ⟨r,s,ri,sx,rs⟩ := ls.edge _ _ h.hi h.hx h.ix
  obtain ⟨d,e,dj,ey,de⟩ := ls.edge _ _ h.hj h.hy h.jy
  have br := h.force no ri sx by' rs
  have ad := h.rev.force no dj ey ax de
  have sa : s = a := ((all d e a s de (Ne.symm ad.1) (Ne.symm ad.2)).resolve_left
    (h.rev.force no dj ey sx de).1).resolve_left (h.rev.force no dj ey sx de).2
  subst s
  have cb : c = r :=
    ((all a b r c (Ne.symm br.2) (Ne.symm rs) br.1).resolve_left
      (Ne.symm ac)).resolve_left (Ne.symm bc)
  refine ⟨?_,cb.symm ▸ ri,fun ib => (h.force no ib ax by' br.2).1 rfl⟩
  intro t ty
  have tr := h.force no ri ax ty rs
  exact ((all r a b t rs (Ne.symm br.1) (Ne.symm br.2)).resolve_left tr.1).resolve_left tr.2

/-- The only two residual positions can be accommodated simultaneously.
If the first assignment fails, one position is forced to b and cannot see y.
If the second fails, another can take c. This exhausts the two positions. -/
theorem Path.bend (h : Path F N U i j x y) (ls : Lists F N p)
    {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ax : p x a) (by' : p y b) (ai : p i a) (cj : p j c)
    (fixed : ∀ t, p y t → t = b) : Paintable F N p := by
  by_cases first : ∀ t, U t → ∃ s, p t s ∧ s ≠ b
  · refine h.make a.castSucc c.castSucc 3 3 b.castSucc
      (.inr ⟨a,ai,rfl⟩) (.inr ⟨c,cj,rfl⟩) (.inl rfl) (.inl rfl)
      (diff ab) (diff (Ne.symm bc)) (Ne.symm (neq _)) (Ne.symm (neq _))
      (neq _) (diff ac) (neq _) ?_
    intro t ht
    obtain ⟨s,st,sb⟩ := first _ ht
    exact ⟨s.castSucc,.inr ⟨s,st,rfl⟩,diff sb,fun _ => Ne.symm (neq _),fun _ => Ne.symm (neq _)⟩
  by_cases second : ∀ t, U t → ∃ s, p t s ∧ s ≠ c ∧ (F.adj y t → b ≠ s)
  · refine h.make a.castSucc 3 3 b.castSucc c.castSucc
      (.inr ⟨a,ai,rfl⟩) (.inl rfl) (.inl rfl) (.inr ⟨b,by',rfl⟩)
      (diff ac) (Ne.symm (neq _)) (Ne.symm (neq _)) (diff bc)
      (neq _) (neq _) (Ne.symm (neq _)) ?_
    intro t ht
    obtain ⟨s,st,sc,bs⟩ := second _ ht
    exact ⟨s.castSucc,.inr ⟨s,st,rfl⟩,diff sc,fun _ => Ne.symm (neq _),fun e => diff (bs e)⟩
  obtain ⟨r,fr⟩ := Classical.not_forall.mp first
  obtain ⟨hr,noR⟩ := Classical.not_imp.mp fr
  obtain ⟨s,fs⟩ := Classical.not_forall.mp second
  obtain ⟨hs,noS⟩ := Classical.not_imp.mp fs
  have see (t) (ht : U t) (yt : F.adj y t) : ∃ u, p t u ∧ b ≠ u := by
    obtain ⟨l,m,ly,mt,lm⟩ := ls.edge _ _ h.hy (h.sub _ ht) yt
    exact ⟨m,mt,(fixed l ly) ▸ lm⟩
  have yr : ¬ F.adj y r := fun e =>
    (see _ hr e).elim fun u t => noR ⟨u,t.1,Ne.symm t.2⟩
  have cs : p s c := by
    by_cases ys : F.adj y s
    · obtain ⟨u,us,bu⟩ := see _ hs ys
      have uc : u = c := Classical.byContradiction fun miss => noS ⟨u,us,miss,fun _ => bu⟩
      exact uc ▸ us
    obtain ⟨u,us⟩ := ls.some _ (h.sub _ hs)
    have uc : u = c := Classical.byContradiction fun miss => noS ⟨u,us,miss,fun e => (ys e).elim⟩
    exact uc ▸ us
  have rs : r ≠ s := fun e => noR ⟨c,e.symm ▸ cs,Ne.symm bc⟩
  refine h.make 3 c.castSucc a.castSucc 3 b.castSucc (.inl rfl) (.inr ⟨c,cj,rfl⟩)
    (.inr ⟨a,ax,rfl⟩) (.inl rfl) (Ne.symm (neq _)) (diff (Ne.symm bc)) (diff ab)
    (Ne.symm (neq _)) (Ne.symm (neq _)) (Ne.symm (neq _)) (neq _) ?_
  intro t ht
  by_cases tr : t = r
  · exact ⟨3,.inl rfl,Ne.symm (neq _),fun _ => neq _,fun e => (yr (tr ▸ e)).elim⟩
  have ts : t = s := Classical.byContradiction fun ne =>
    Nat.not_le_of_gt (Nat.lt_succ_of_le h.few) (triple_size ht hr hs tr ne rs)
  exact ⟨c.castSucc,.inr ⟨c,ts.symm ▸ cs,rfl⟩,diff (Ne.symm bc),fun _ => diff ac,
    fun _ => Ne.symm (neq _)⟩

theorem Path.done (h : Path F N U i j x y) (ls : Lists F N p) : Paintable F N p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,ax⟩ := ls.some _ h.hx
  obtain ⟨b,by'⟩ := ls.some _ h.hy
  obtain ⟨c,ac,bc⟩ := third a b
  obtain ⟨yb,ic,ib⟩ := h.rigid ls no ax by' ac bc
  obtain ⟨xa,jc,ja⟩ := h.rev.rigid ls no by' ax bc ac
  have ab := Ne.symm (h.force no ic ax by' (Ne.symm ac)).2
  obtain ⟨r,s,ri,sj,rs⟩ := ls.edge _ _ h.hi h.hj h.ij
  rcases all a b c r ab ac bc with ra|rb|rc
  · exact no (h.bend ls ab ac bc ax by' (ra ▸ ri) jc yb)
  · exact ib (rb ▸ ri)
  rcases all a b c s ab ac bc with sa|sb|sc
  · exact ja (sa ▸ sj)
  · exact no (h.rev.bend ls (Ne.symm ab) bc ac by' ax (sb ▸ sj) ic xa)
  · exact rs (rc.trans sc.symm)

theorem bip (cap : ∀ A : Set67, (∀ t, A t → N t) → Independent F A → count A ≤ 3)
    (ls : Lists F N p) (split : Link.Bip F N) : Paintable F N p := by
  obtain ⟨b,hb⟩ := split
  apply Classical.byContradiction
  intro no
  have fixed (x) (hx : N x) (r s) (hr : p x r) (hs : p x s) : r = s := by
    apply Classical.byContradiction
    intro rs
    let A := fun t => N t ∧ b t = b x
    have few := cap A (fun _ h => h.1) (fun u v hu hv e =>
      hb _ _ hu.1 hv.1 e (hu.2.trans hv.2.symm))
    let B := fun t => A t ∧ t ≠ x
    have lt := count_lt (S := B) (T := A) (fun _ h => h.1) (v := x) ⟨hx,rfl⟩ (fun h => h.2 rfl)
    have forced (a : Fin 3) : ∃ t, B t ∧ ∀ i, p t i → i = a := by
      apply Classical.byContradiction
      intro miss
      have pick (t) (ht : A t) : ∃ i, p t i ∧ i ≠ a := by
        apply Classical.byContradiction
        intro must
        have only (i) (hi : p t i) : i = a :=
          Classical.byContradiction fun ne => must ⟨i,hi,ne⟩
        by_cases tx : t = x
        · subst t
          exact rs ((only _ hr).trans (only _ hs).symm)
        exact miss ⟨t,⟨ht,tx⟩,only⟩
      let f := fun t => if h : A t then (Classical.choose (pick t h)).castSucc else 3
      apply no
      refine ⟨f,a.castSucc,?_,?_⟩
      · intro t _
        by_cases h : A t
        · simp only [f,h,dif_pos]
          have w := Classical.choose_spec (pick t h)
          exact ⟨.inr ⟨_,w.1,rfl⟩,diff w.2⟩
        · exact ⟨.inl (by simp [f,h]),by simpa [f,h] using Ne.symm (neq a)⟩
      intro u v hu hv e
      have q := hb _ _ hu hv e
      by_cases au : A u <;> by_cases av : A v
      · exact (q (au.2.trans av.2.symm)).elim
      · simp only [f,au,av,dif_pos]; exact neq _
      · simp only [f,au,av,dif_pos]; exact Ne.symm (neq _)
      · have uo : b u ≠ b x := fun g => au ⟨hu,g⟩
        have vo : b v ≠ b x := fun g => av ⟨hv,g⟩
        exact (q (by cases h : b u <;> cases k : b v <;> cases t : b x <;>
          first | rfl | simp [h,k,t] at uo vo)).elim
    obtain ⟨u,hu,fu⟩ := forced 0
    obtain ⟨v,hv,fv⟩ := forced 1
    obtain ⟨w,hw,fw⟩ := forced 2
    have sep (t z) (ht : B t) {c d : Fin 3} (f : ∀ i, p t i → i = c)
        (g : ∀ i, p z i → i = d) (cd : c ≠ d) : t ≠ z := by
      rintro rfl
      obtain ⟨a,ha⟩ := ls.some _ ht.1.1
      exact cd ((f _ ha).symm.trans (g _ ha))
    have := triple_size hu hv hw (sep _ _ hu fu fv (by decide)) (sep _ _ hu fu fw (by decide))
      (sep _ _ hv fv fw (by decide))
    omega
  let f := fun x => if h : N x then (Classical.choose (ls.some x h)).castSucc else 3
  apply no
  refine ⟨f,3,?_,?_⟩
  · intro x hx
    simp only [f,hx,dif_pos]
    exact ⟨.inr ⟨_,Classical.choose_spec (ls.some x hx),rfl⟩,neq _⟩
  intro x y hx hy e
  simp only [f,hx,hy,dif_pos]
  obtain ⟨r,s,hr,hs,rs⟩ := ls.edge _ _ hx hy e
  rw [fixed x hx _ _ (Classical.choose_spec (ls.some x hx)) hr,
    fixed y hy _ _ (Classical.choose_spec (ls.some y hy)) hs]
  exact diff rs

theorem small_lists (tf : TriangleFreeOn F N) (six : count N = 6)
    (cap : ∀ A : Set67, (∀ t, A t → N t) → Independent F A → count A ≤ 3)
    (ls : Lists F N p) : Paintable F N p := by
  by_cases b : Link.Bip F N
  · exact bip cap ls b
  obtain ⟨a,i,j,h,off,_,_⟩ := Link.compressed tf (Nat.le_of_eq six) b
  obtain ⟨x,hx,ax,ix⟩ := h.arm b
  obtain ⟨y,hy,ay,jy⟩ := h.symm.arm b
  have iy : ¬ F.adj i y := fun e => tf i j y h.left h.right hy ⟨h.edge,jy,F.symm e⟩
  have jx : ¬ F.adj j x := fun e => tf j i x h.right h.left hx ⟨F.symm h.edge,ix,F.symm e⟩
  have xy : ¬ F.adj x y := by
    intro e
    rcases h.unique _ _ hx hy e (ax.trans ay.symm) with hi|hj
    · exact Bool.noConfusion (ax.symm.trans (hi.1.symm ▸ h.pi'))
    · exact Bool.noConfusion (ax.symm.trans (hj.1.symm ▸ h.pj'))
  have ne : x ≠ y := fun e => iy (e ▸ ix)
  let U := fun t => N t ∧ a t = true ∧ t ≠ i ∧ t ≠ j
  apply Path.done (U := U) (i := i) (j := j) (x := x) (y := y) _ ls
  refine ⟨h.left,h.right,hx,hy,ix,h.edge,jy,iy,jx,xy,ne,fun _ h => h.1,?_,?_,?_,?_,?_⟩
  · intro u v hu hv e
    exact (h.unique _ _ hu.1 hv.1 e (hu.2.1.trans hv.2.1.symm)).elim
      (fun hi => hu.2.2.1 hi.1) (fun hj => hu.2.2.2 hj.1)
  · intro t ht e
    exact (h.unique _ _ h.left ht.1 e (h.pi'.trans ht.2.1.symm)).elim
      (fun hj => ht.2.2.2 hj.2) (fun hi => ht.2.2.1 hi.2)
  · intro t ht e
    exact (h.unique _ _ h.right ht.1 e (h.pj'.trans ht.2.1.symm)).elim
      (fun hj => ht.2.2.2 hj.2) (fun hi => ht.2.2.1 hi.2)
  · have lt : count (fun t => N t ∧ a t = true ∧ t ≠ i) < Link.size N a :=
      count_lt (fun _ e => ⟨e.1,e.2.1⟩) (v := i) ⟨h.left,h.pi'⟩ (fun e => e.2.2 rfl)
    have lt' : count U < count (fun t => N t ∧ a t = true ∧ t ≠ i) :=
      count_lt (fun _ e => ⟨e.1,e.2.1,e.2.2.1⟩) (v := j)
        ⟨h.right,h.pj',Ne.symm (ne_edge h.edge)⟩ (fun e => e.2.2.2 rfl)
    have := Link.partition N a
    omega
  · intro t ht
    by_cases ti : t = i
    · exact .inl ti
    right
    by_cases tj : t = j
    · exact .inl tj
    right
    cases at' : a t
    · let B := fun z => N z ∧ Link.flip a z = true
      have tx : B x := ⟨hx,by simp [Link.flip,ax]⟩
      have ty : B y := ⟨hy,by simp [Link.flip,ay]⟩
      have tt : B t := ⟨ht,by simp [Link.flip,at']⟩
      by_cases ex : t = x
      · exact .inl ex
      by_cases ey : t = y
      · exact .inr (.inl ey)
      have := triple_size tt tx ty ex ey ne
      change count B = 2 at off
      omega
    · exact .inr (.inr ⟨ht,at',ti,tj⟩)

variable {Y : Set67} {v : V}

theorem three_labels (tight : TightTen F Y) (hv : Y v) (six : count (Nbr F Y v) = 6) :
    ∃ pick : Fin 3 → V, (∀ i, Away F Y v (pick i)) ∧
      (∀ t, Away F Y v t → ∃ i, pick i = t) ∧ ∀ i j, i ≠ j → F.adj (pick i) (pick j) := by
  let R := Away F Y v
  have n : count R = 3 := by
    have sz := size_diff (A := Nbr F Y v) (Y := Y) (fun _ h => h.1)
    have vn : Minus Y (Nbr F Y v) v := ⟨hv,fun e => F.loopless _ e.2⟩
    have nr := size_diff (A := fun t => t = v) (Y := Minus Y (Nbr F Y v)) (fun _ e => e.symm ▸ vn)
    rw [count_singleton] at nr
    change count R + 1 = _ at nr
    have := tight.1.1
    omega
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := find_three (Nat.le_of_eq n.symm)
  let pick : Fin 3 → V := fun i => if i = 0 then x else if i = 1 then y else z
  have idx : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide +kernel
  have sub (i) : R (pick i) := by unfold pick; split <;> first | assumption | split <;> assumption
  refine ⟨pick,sub,?_,?_⟩
  · intro t ht
    by_cases a : t = x
    · exact ⟨0,a.symm⟩
    by_cases b : t = y
    · exact ⟨1,b.symm⟩
    by_cases c : t = z
    · exact ⟨2,c.symm⟩
    let S := fun u => R u ∧ u ≠ t
    have lt := count_lt (S := S) (T := R) (fun _ h => h.1) ht (fun h => h.2 rfl)
    have := triple_size (Y := S) ⟨hx,Ne.symm a⟩ ⟨hy,Ne.symm b⟩
      ⟨hz,Ne.symm c⟩ xy xz yz
    omega
  · intro i j ne
    apply tight.2.2 v hv six _ _ (sub i) (sub j)
    rcases idx i with rfl|rfl|rfl <;> rcases idx j with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact xy | exact xz | exact yz
            | exact Ne.symm xy | exact Ne.symm xz | exact Ne.symm yz

/-- The three nonneighbours form a triangle and give each of the six
    positions a nonempty list. Two adjacent positions cannot both be
    forced to a single common label by K₄-freeness. -/
theorem use_pivot (k : K4Free F) (tight : TightTen F Y) (hv : Y v)
    (six : count (Nbr F Y v) = 6) : FourOn F Y := by
  obtain ⟨pick,sub,onto,cl⟩ := three_labels tight hv six
  let N := Nbr F Y v
  let R := Away F Y v
  let p : P := fun t i => ¬ F.adj t (pick i)
  have avail (x) (_hx : N x) : ∃ r, p x r := by
    apply Classical.byContradiction
    intro no
    have sees (r) : F.adj x (pick r) := Classical.byContradiction fun miss => no ⟨r,miss⟩
    exact k x _ _ _ (sees 0) (sees 1) (sees 2)
      ⟨cl 0 1 (by decide),cl 1 2 (by decide),cl 2 0 (by decide)⟩
  have ls : Lists F N p := by
    refine ⟨avail,?_⟩
    intro x y hx hy e
    obtain ⟨r,rx⟩ := avail _ hx
    obtain ⟨s,sy⟩ := avail _ hy
    by_cases rs : r = s
    case neg => exact ⟨r,s,rx,sy,rs⟩
    subst s
    apply Classical.byContradiction
    intro no
    have misses (t) (ne : t ≠ r) : F.adj x (pick t) ∧ F.adj y (pick t) :=
      ⟨Classical.byContradiction (fun miss => no ⟨t,r,miss,sy,ne⟩),
        Classical.byContradiction (fun miss => no ⟨r,t,rx,miss,Ne.symm ne⟩)⟩
    have two : ∀ r : Fin 3, ∃ i j : Fin 3, i ≠ r ∧ j ≠ r ∧ i ≠ j := by decide +kernel
    obtain ⟨i,j,ir,jr,ij⟩ := two r
    exact k x y (pick i) (pick j) e (misses i ir).1 (misses j jr).1
      ⟨(misses i ir).2,cl _ _ ij,F.symm (misses j jr).2⟩
  have tf : TriangleFreeOn F N := fun x y z hx hy hz => k v x y z hx.2 hy.2 hz.2
  obtain ⟨c,m,ok,proper⟩ := small_lists tf six
    (fun A sa => tight.1.2.2.1 A (fun _ h => (sa _ h).1)) ls
  let label : V → Fin 3 := fun x => if h : R x then Classical.choose (onto x h) else 0
  have back (x) (hx : R x) : pick (label x) = x := by
    simp only [label,hx,dif_pos]
    exact Classical.choose_spec (onto x hx)
  let f := fun x => if x = v then m else if N x then c x else (label x).castSucc
  have fv : f v = m := by simp [f]
  have fn (x) (hx : N x) : f x = c x := by
    have ne := Ne.symm (ne_edge hx.2)
    simp [f,hx,ne]
  have fr (x) (hx : R x) : f x = (label x).castSucc := by
    have nn : ¬ N x := hx.1.2
    have nv : x ≠ v := hx.2
    simp [f,nn,nv]
  have side (x y) (hx : N x) (hy : R y) (e : F.adj x y) : f x ≠ f y := by
    rw [fn _ hx,fr _ hy]
    intro eq
    rcases (ok x hx).1 with a|⟨r,hr,a⟩
    · exact neq _ (eq.symm.trans a)
    have rEq : r = label y := Fin.ext (congrArg (@Fin.val 4) (a.symm.trans eq))
    apply hr
    rw [rEq,back y hy]
    exact e
  have root (x) (hx : Y x) (e : F.adj v x) : f x ≠ f v := by
    have nx : N x := ⟨hx,e⟩
    rw [fn x nx,fv]
    exact (ok x nx).2
  refine ⟨f,?_⟩
  intro x y hx hy e
  by_cases xv : x = v
  · subst x
    exact Ne.symm (root y hy e)
  by_cases yv : y = v
  · subst y
    exact root x hx (F.symm e)
  by_cases nx : N x <;> by_cases ny : N y
  · rw [fn x nx,fn y ny]
    exact proper _ _ nx ny e
  · exact side _ _ nx ⟨⟨hy,ny⟩,yv⟩ e
  · exact Ne.symm (side _ _ ny ⟨⟨hx,nx⟩,xv⟩ (F.symm e))
  · have rx : R x := ⟨⟨hx,nx⟩,xv⟩
    have ry : R y := ⟨⟨hy,ny⟩,yv⟩
    rw [fr _ rx,fr _ ry]
    apply diff
    intro eq
    exact ne_edge e ((back _ rx).symm.trans ((congrArg pick eq).trans (back _ ry)))
end Palette

theorem four_ten {G : Host} (hk : K4Free G) : ∀ Y : Set67, count Y = 10 → Four G Y :=
  ten_pivot hk fun _ tight _ hv d =>
    four_iff.mpr (Palette.use_pivot (hk.mono (marked_sub G)) tight hv d)

end Erdos151.Order67.Selection32
