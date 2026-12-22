import order67_lean.selection32.Start

/-!
A structural replacement for the order-six enumeration. Either three colours
suffice or a sixth vertex sees all other five, with no independent triple
among them. In the second case any use of the fourth colour on a triangle-free
link forces the other link vertices into an independent pair.
-/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open WitnessCore (TriangleFreeOn)
open scoped Classical

namespace Small
variable {G : Host} {Y A : Set67} {x y z : V}

def Three (G : Host) (Y : Set67) : Prop :=
  ∃ c : V → Fin 3, ∀ x y, Y x → Y y → G.adj x y → c x ≠ c y

def Nbr (G : Host) (Y : Set67) (v : V) : Set67 := fun x => Y x ∧ G.adj v x

def Minus (Y A : Set67) : Set67 := fun x => Y x ∧ ¬ A x

theorem size_diff (sub : ∀ x, A x → Y x) : count (Minus Y A) + count A = count Y := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.1) sub (fun _ h => h.2)
  · exact count_cover_le fun x h => (Classical.em (A x)).symm.imp_left (fun na => ⟨h,na⟩)

theorem exists_mem (h : 1 ≤ count Y) : ∃ x, Y x := by
  apply Classical.byContradiction
  intro no
  have := count_empty (S := Y) (fun x hx => no ⟨x,hx⟩)
  omega

theorem triple_size (hx : Y x) (hy : Y y) (hz : Y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    3 ≤ count Y := by
  let A := fun t => t = x ∨ t = y
  have a : count (fun t => t = x) < count A :=
    count_lt (fun _ h => .inl h) (.inr rfl : A y) (Ne.symm xy)
  rw [count_singleton] at a
  have b : count A < count Y := count_lt (by rintro _ (rfl|rfl) <;> assumption)
    hz (fun h => h.elim (Ne.symm xz) (Ne.symm yz))
  omega

theorem find_three (h : 3 ≤ count Y) :
    ∃ x y z, Y x ∧ Y y ∧ Y z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := exists_mem (Y := Y) (by omega)
  have e := size_diff (A := fun t => t = x) (Y := Y) (fun _ e => e.symm ▸ hx)
  rw [count_singleton] at e
  let R := Minus Y (fun t => t = x)
  obtain ⟨y,hy⟩ := exists_mem (Y := R) (by unfold R; omega)
  have f := size_diff (A := fun t => t = y) (Y := R) (fun _ e => e.symm ▸ hy)
  rw [count_singleton] at f
  change count R + 1 = _ at e
  obtain ⟨z,hz⟩ := exists_mem (Y := Minus R (fun t => t = y)) (by omega)
  exact ⟨x,y,z,hx,hy.1,hz.1.1,Ne.symm hy.2,Ne.symm hz.1.2,Ne.symm hz.2⟩

theorem pair_size (hx : Y x) (hy : Y y) (ne : x ≠ y) : 2 ≤ count Y := by
  have := count_lt (S := fun t => t = x) (T := Y) (fun _ e => e.symm ▸ hx) hy (Ne.symm ne)
  rw [count_singleton] at this
  exact this

theorem pair_set (hx : Y x) (hy : Y y) (ne : x ≠ y) (nonedge : ¬ G.adj x y) :
    ∃ A : Set67, (∀ t, A t → Y t) ∧ Independent G A ∧ count A = 2 := by
  let A := fun t => t = x ∨ t = y
  refine ⟨A,by rintro _ (rfl|rfl) <;> assumption,?_,?_⟩
  · rintro _ _ (rfl|rfl) (rfl|rfl) e
    · exact G.loopless _ e
    · exact nonedge e
    · exact nonedge (G.symm e)
    · exact G.loopless _ e
  · have lo := pair_size (Y := A) (.inl rfl) (.inr rfl) ne
    have hi := count_cover_le (S := fun t => t = x) (T := fun t => t = y)
      (U := A) (fun _ h => h)
    rw [count_singleton,count_singleton] at hi
    omega

theorem ne_edge (e : G.adj x y) : x ≠ y := fun h => G.loopless _ (h ▸ e)

theorem tri_three (tf : TriangleFreeOn G Y) (small : count Y ≤ 7) : Three G Y := by
  obtain ⟨b,one⟩ := WitnessCore.split_of_le_seven tf small
  let c := fun t => if b t then (1 : Fin 3) else 0
  have same (x y) (h : c x = c y) : b x = b y := by
    cases bx : b x <;> cases by' : b y <;> simp_all [c]
  by_cases bad : ∃ x y, Y x ∧ Y y ∧ G.adj x y ∧ b x = b y
  · obtain ⟨x,y,hx,hy,xy,eq⟩ := bad
    refine ⟨fun t => if t = x then 2 else c t,?_⟩
    intro i j hi hj e h
    by_cases ix : i = x
    · have jx : j ≠ x := fun hj => ne_edge e (ix.trans hj.symm)
      simp [ix,jx,c] at h
      split at h <;> contradiction
    by_cases jx : j = x
    · simp [ix,jx,c] at h
      split at h <;> contradiction
    simp only [ix,jx,if_false] at h
    exact (one hi hj e (same i j h) hx hy xy eq).elim (fun a => ix a.1) (fun a => jx a.2)
  · exact ⟨c,fun x y hx hy xy h => bad ⟨x,y,hx,hy,xy,same x y h⟩⟩

/-- A triangle-free set with an independent subset missing at most two vertices
is bipartite. If those vertices are adjacent, use the neighbourhood of one of
them as a colour class. -/
theorem two (tf : TriangleFreeOn G Y) (ind : Independent G A) (sm : count (Minus Y A) ≤ 2) :
    ∃ b : V → Bool, ∀ x y, Y x → Y y → G.adj x y → b x ≠ b y := by
  let B := Minus Y A
  by_cases edge : ∃ i j, B i ∧ B j ∧ G.adj i j
  · obtain ⟨i,j,hi,hj,ij⟩ := edge
    have only (x) (hx : B x) : x = i ∨ x = j := by
      by_cases xi : x = i
      · exact .inl xi
      right
      apply Classical.byContradiction
      intro xj
      exact Nat.not_le_of_gt (show count B < 3 from Nat.lt_succ_of_le sm)
        (triple_size hx hi hj xi xj (ne_edge ij))
    have see (x) (hx : Y x) (miss : ¬ G.adj i x) : x = i ∨ A x := by
      by_cases ax : A x
      · exact .inr ax
      exact .inl ((only x ⟨hx,ax⟩).resolve_right (fun e => miss (e.symm ▸ ij)))
    refine ⟨fun x => decide (G.adj i x),?_⟩
    intro x y hx hy xy h
    have eq := decide_eq_decide.mp h
    by_cases ix : G.adj i x
    · exact tf i x y hi.1 hx hy ⟨ix,xy,G.symm (eq.mp ix)⟩
    have iy := mt eq.mpr ix
    exact (see x hx ix).elim (fun xi => iy (xi ▸ xy)) (fun ax =>
      (see y hy iy).elim (fun yi => ix (yi ▸ G.symm xy)) (fun ay => ind _ _ ax ay xy))
  · refine ⟨fun x => decide (A x),?_⟩
    intro x y hx hy xy h
    have eq : A x ↔ A y := decide_eq_decide.mp h
    by_cases ax : A x
    · exact ind x y ax (eq.mp ax) xy
    exact edge ⟨x,y,⟨hx,ax⟩,⟨hy,mt eq.mpr ax⟩,xy⟩

theorem inject3 (h : count Y ≤ 3) :
    ∃ c : V → Fin 3, ∀ x y, Y x → Y y → c x = c y → x = y := by
  have inj (k : Nat) (S : Set67) (hk : count S ≤ k) :
      ∃ f : V → Nat, (∀ x, S x → f x < k) ∧
        ∀ x y, S x → S y → f x = f y → x = y := by
    induction k generalizing S with
    | zero =>
      have no (x) (hx : S x) : False := by
        have t := count_mono (S := fun i => i = x) (T := S) (fun _ e => e.symm ▸ hx)
        rw [count_singleton] at t
        omega
      exact ⟨fun _ => 0,fun _ hx => (no _ hx).elim,fun _ _ hx => (no _ hx).elim⟩
    | succ k ih =>
      by_cases e : ∃ x, S x
      · obtain ⟨v,hv⟩ := e
        let R := fun t => S t ∧ t ≠ v
        have lt := count_lt (S := R) (T := S) (fun _ ht => ht.1) hv (fun hr => hr.2 rfl)
        obtain ⟨f,hf,inj⟩ := ih R (by omega)
        refine ⟨fun x => if x = v then k else f x,?_,?_⟩
        · intro x hx
          by_cases xv : x = v
          · simp [xv]
          simp [xv,Nat.lt_succ_of_lt (hf _ ⟨hx,xv⟩)]
        · intro x y hx hy he
          by_cases xv : x = v <;> by_cases yv : y = v <;> simp only [xv,yv,if_true,if_false] at he
          · exact xv.trans yv.symm
          · exact (Nat.ne_of_lt (hf _ ⟨hy,yv⟩) he.symm).elim
          · exact (Nat.ne_of_lt (hf _ ⟨hx,xv⟩) he).elim
          · exact inj _ _ ⟨hx,xv⟩ ⟨hy,yv⟩ he
      · exact ⟨fun _ => 0,fun _ h => (e ⟨_,h⟩).elim,fun _ _ h => (e ⟨_,h⟩).elim⟩
  obtain ⟨f,lt,eq⟩ := inj 3 Y h
  refine ⟨fun x => if hx : Y x then ⟨f x,lt x hx⟩ else 0,?_⟩
  intro x y hx hy hc
  exact eq x y hx hy (by simpa [hx,hy] using hc)

/-- Three positions have at most one forbidden colour apiece (3 means none).
The only obstacle is a single common forbidden colour. -/
private theorem assign : ∀ x y z : Fin 4, (∀ i : Fin 3, x.val = i.val → y.val = i.val →
    z.val = i.val → False) → ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      x.val ≠ a.val ∧ y.val ≠ b.val ∧ z.val ≠ c.val := by
  decide +kernel

/-- A subcubic graph through order six with a triangle is three-colourable.
Each corner has room for at most one other neighbour. -/
theorem subcubic (hk : K4Free G) (h : count Y ≤ 6)
    (deg : ∀ v, Y v → count (Nbr G Y v) ≤ 3)
    (hx : Y x) (hy : Y y) (hz : Y z) (tri : Tri G x y z) : Three G Y := by
  have xy := ne_edge tri.1
  have yz := ne_edge tri.2.1
  have zx := ne_edge tri.2.2
  let A := fun t => t = x ∨ t = y ∨ t = z
  let R := Minus Y A
  have sub (t) (ht : A t) : Y t := by rcases ht with rfl|rfl|rfl <;> assumption
  have card : 3 ≤ count A := triple_size (.inl rfl : A x) (.inr (.inl rfl) : A y)
    (.inr (.inr rfl) : A z) xy (Ne.symm zx) yz
  have nr := size_diff sub
  obtain ⟨c,inj⟩ := inject3 (Y := R) (by unfold R; omega)
  have forbidden (v a b : V) (hv : Y v) (aa : A a) (ab : A b) (tr : Tri G v a b) :
      ∃ f : Fin 4, (∀ t, R t → G.adj v t → f.val = (c t).val) ∧
        ∀ i : Fin 3, f.val = i.val → ∃ t, R t ∧ G.adj v t ∧ c t = i := by
    let B := fun t => R t ∧ G.adj v t
    let D := fun t => t = a ∨ t = b
    have twoD := pair_size (Y := D) (.inl rfl) (.inr rfl) (ne_edge tr.2.1)
    have few := count_disjoint_le (S := D) (T := B) (U := Nbr G Y v)
      (by rintro _ (rfl|rfl); exact ⟨sub _ aa,tr.1⟩; exact ⟨sub _ ab,G.symm tr.2.2⟩)
      (fun _ h => ⟨h.1.1,h.2⟩) (by rintro _ (rfl|rfl) ht; exact ht.1.2 aa; exact ht.1.2 ab)
    have := deg v hv
    by_cases any : ∃ t, B t
    · obtain ⟨t,ht⟩ := any
      refine ⟨(c t).castSucc,?_,fun i hi => ⟨t,ht.1,ht.2,Fin.ext hi⟩⟩
      intro s hs vs
      have : t = s := by
        apply Classical.byContradiction
        intro ne
        have := pair_size ht (show B s from ⟨hs,vs⟩) ne
        omega
      rw [← this]
      rfl
    · exact ⟨3,fun t ht vt => (any ⟨t,ht,vt⟩).elim,fun i hi => by omega⟩
  obtain ⟨f,fx,xf⟩ := forbidden x y z hx (.inr (.inl rfl)) (.inr (.inr rfl)) tri
  obtain ⟨g,gy,yg⟩ := forbidden y z x hy (.inr (.inr rfl)) (.inl rfl) tri.rotate
  obtain ⟨l,lz,zl⟩ := forbidden z x y hz (.inl rfl) (.inr (.inl rfl)) tri.rotate.rotate
  have no (i : Fin 3) (fi : f.val = i.val) (gi : g.val = i.val) (li : l.val = i.val) : False := by
    obtain ⟨t,ht,xt,et⟩ := xf i fi
    obtain ⟨u,hu,yu,eu⟩ := yg i gi
    obtain ⟨v,hv,zv,ev⟩ := zl i li
    have tu := inj _ _ ht hu (et.trans eu.symm)
    have tv := inj _ _ ht hv (et.trans ev.symm)
    subst u v
    exact hk t x y z (G.symm xt) (G.symm yu) (G.symm zv) tri
  obtain ⟨r,s,t,rs,st,tr,fr,gs,lt⟩ := assign f g l no
  let paint := fun v => if v = x then r else if v = y then s else if v = z then t else c v
  have px : paint x = r := by simp [paint]
  have py : paint y = s := by simp [paint,Ne.symm xy]
  have pz : paint z = t := by simp [paint,zx,Ne.symm yz]
  have other (v) (hv : R v) : paint v = c v := by
    have no := hv.2
    simp only [A,not_or] at no
    simp [paint,no]
  have sep (u v) (hu : A u) (hv : R v) (e : G.adj u v) (eq : paint u = paint v) : False := by
    rw [other _ hv] at eq
    rcases hu with rfl|rfl|rfl
    · exact fr ((fx v hv e).trans (congrArg Fin.val (eq.symm.trans px)))
    · exact gs ((gy v hv e).trans (congrArg Fin.val (eq.symm.trans py)))
    · exact lt ((lz v hv e).trans (congrArg Fin.val (eq.symm.trans pz)))
  refine ⟨paint,?_⟩
  intro u v hu hv e eq
  by_cases au : A u
  · by_cases av : A v
    · rcases au with rfl|rfl|rfl <;> rcases av with rfl|rfl|rfl <;>
        first | exact G.loopless _ e | simp only [px,py,pz] at eq; solve
          | exact rs eq | exact rs eq.symm | exact st eq | exact st eq.symm
          | exact tr eq | exact tr eq.symm
    exact sep u v au ⟨hv,av⟩ e eq
  by_cases av : A v
  · exact sep v u av ⟨hu,au⟩ (G.symm e) eq.symm
  have ru : R u := ⟨hu,au⟩
  have rv : R v := ⟨hv,av⟩
  rw [other _ ru,other _ rv] at eq
  exact ne_edge e (inj _ _ ru rv eq)

def AlphaTwo (G : Host) (Y : Set67) : Prop :=
  ∀ A : Set67, (∀ t, A t → Y t) → Independent G A → count A ≤ 2

theorem pair_triangleFree (tf : TriangleFreeOn G Y) (h : 3 ≤ count Y) :
    ∃ A : Set67, (∀ t, A t → Y t) ∧ Independent G A ∧ count A = 2 := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := find_three h
  by_cases e : G.adj x y
  · by_cases f : G.adj y z
    · exact pair_set hz hx (Ne.symm xz) (fun g => tf x y z hx hy hz ⟨e,f,g⟩)
    exact pair_set hy hz yz f
  exact pair_set hx hy xy e

/-- Either three colours suffice, or a universal pivot has five neighbours
    and all independent subsets of the neighbourhood have order at most two. -/
theorem classify (hk : K4Free G) (h : count Y ≤ 6) :
    Three G Y ∨ ∃ v, Y v ∧ count (Nbr G Y v) = 5 ∧ AlphaTwo G (Nbr G Y v) := by
  by_cases big : ∃ v, Y v ∧ 4 ≤ count (Nbr G Y v)
  case neg =>
    left
    by_cases triangle : ∃ x y z, Y x ∧ Y y ∧ Y z ∧ Tri G x y z
    · obtain ⟨x,y,z,hx,hy,hz,t⟩ := triangle
      exact subcubic hk h (by
        intro v hv
        have : ¬ 4 ≤ count (Nbr G Y v) := fun g => big ⟨v,hv,g⟩
        omega) hx hy hz t
    exact tri_three (fun x y z hx hy hz t => triangle ⟨x,y,z,hx,hy,hz,t⟩) (by omega)
  obtain ⟨v,hv,large⟩ := big
  let N := Nbr G Y v
  have tf : TriangleFreeOn G N := fun x y z hx hy hz => hk v x y z hx.2 hy.2 hz.2
  have sub (x) (hx : N x) : Y x := hx.1
  have lt : count N < count Y := count_lt sub hv (fun hn => G.loopless _ hn.2)
  change 4 ≤ count N at large
  by_cases enough : ∃ A : Set67, (∀ t, A t → N t) ∧ Independent G A ∧ count N ≤ count A + 2
  · left
    obtain ⟨A,sa,ind,ca⟩ := enough
    obtain ⟨b,ok⟩ := two tf ind (by have := size_diff sa; omega)
    let R := Minus Y N
    have small : count R ≤ 2 := by
      have := size_diff sub
      unfold R
      omega
    have vr : R v := ⟨hv,fun hn => G.loopless v hn.2⟩
    have quiet : Independent G R := by
      intro x y hx hy e
      have xv : x ≠ v := fun eq => hy.2 ⟨hy.1,eq ▸ e⟩
      have yv : y ≠ v := fun eq => hx.2 ⟨hx.1,eq ▸ G.symm e⟩
      have := triple_size hx hy vr (ne_edge e) xv yv
      omega
    refine ⟨fun t => if N t then (if b t then 1 else 0) else 2,?_⟩
    intro x y hx hy e eq
    by_cases nx : N x <;> by_cases ny : N y
    · have := ok x y nx ny e
      cases bx : b x <;> cases by' : b y <;> simp [nx,ny,bx,by'] at this eq
    · cases bx : b x <;> simp [nx,ny,bx] at eq
    · cases by' : b y <;> simp [nx,ny,by'] at eq
    · exact quiet x y ⟨hx,nx⟩ ⟨hy,ny⟩ e
  obtain ⟨A,sa,ind,ca⟩ := pair_triangleFree tf (by omega)
  have sz : count N = 5 := by
    have : ¬ count N ≤ count A + 2 := fun p => enough ⟨A,sa,ind,p⟩
    omega
  right
  refine ⟨v,hv,sz,?_⟩
  intro U su iu
  have : ¬ count N ≤ count U + 2 := fun p => enough ⟨U,su,iu,p⟩
  omega

theorem universal (h : count Y ≤ 6) {v} (hv : Y v) (n : count (Nbr G Y v) = 5)
    (x) (hx : Y x) (xv : x ≠ v) : Nbr G Y v x := by
  have := size_diff (Y := Y) (A := Nbr G Y v) (fun _ h => h.1)
  apply Classical.byContradiction
  intro no
  have := pair_size (Y := Minus Y (Nbr G Y v)) ⟨hx,no⟩
    ⟨hv,fun e => G.loopless v e.2⟩ xv
  omega

private theorem notThree : ∀ i : Fin 3, (3 : Fin 4) ≠ i.castSucc := by decide +kernel

theorem shade (hk : K4Free G) (h : count Y ≤ 6) :
    ∃ col : V → Fin 4, (∀ x y, Y x → Y y → G.adj x y → col x ≠ col y) ∧
      ∀ L : Set67, (∀ x, L x → Y x) → TriangleFreeOn G L →
        ∃ a, ∀ x, L x → a ≠ col x := by
  rcases classify hk h with ⟨c,hc⟩|⟨v,hv,n,alpha⟩
  · exact ⟨fun x => (c x).castSucc,fun x y hx hy xy eq =>
      hc x y hx hy xy (Fin.ext (congrArg (@Fin.val 4) eq)),fun _ _ _ => ⟨3,fun x _ => by
        change (3 : Fin 4) ≠ (c x).castSucc
        exact notThree _⟩⟩
  let N := Nbr G Y v
  have tf : TriangleFreeOn G N := fun x y z hx hy hz => hk v x y z hx.2 hy.2 hz.2
  obtain ⟨c,hc⟩ := tri_three tf (by unfold N; omega)
  let col := fun x => if x = v then (3 : Fin 4) else (c x).castSucc
  have u := universal h hv n
  have neq (x) : (3 : Fin 4) ≠ (c x).castSucc := notThree _
  refine ⟨col,?_,?_⟩
  · intro x y hx hy e eq
    by_cases xv : x = v <;> by_cases yv : y = v
    · exact ne_edge e (xv.trans yv.symm)
    · exact neq y (by simpa only [col,xv,yv,if_true,if_false] using eq)
    · exact neq x (by simpa only [col,xv,yv,if_true,if_false] using eq.symm)
    · simp only [col,xv,yv,if_false] at eq
      exact hc _ _ (u x hx xv) (u y hy yv) e (Fin.ext (congrArg (@Fin.val 4) eq))
  intro L sub free
  by_cases lv : L v
  case neg =>
    refine ⟨3,fun x hx => ?_⟩
    have xv : x ≠ v := fun e => lv (e ▸ hx)
    simpa only [col,xv,if_false] using neq x
  let A := fun x => L x ∧ x ≠ v
  have sa (x) (hx : A x) : N x := u x (sub x hx.1) hx.2
  have small := alpha A sa (fun x y hx hy e =>
    free v x y lv hx.1 hy.1 ⟨(sa _ hx).2,e,G.symm (sa _ hy).2⟩)
  apply Classical.byContradiction
  intro all
  have sees (i : Fin 3) : ∃ x, A x ∧ c x = i := by
    apply Classical.byContradiction
    intro miss
    apply all
    refine ⟨i.castSucc,?_⟩
    intro x hx eq
    by_cases xv : x = v
    · simp only [col,xv,if_true] at eq
      exact notThree _ eq.symm
    simp only [col,xv,if_false] at eq
    exact miss ⟨_,⟨hx,xv⟩,Fin.ext (congrArg (@Fin.val 4) eq.symm)⟩
  obtain ⟨x,hx,ex⟩ := sees 0
  obtain ⟨y,hy,ey⟩ := sees 1
  obtain ⟨z,hz,ez⟩ := sees 2
  have := triple_size hx hy hz (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
  omega

/-- R(3,3) in the form needed after removing an independent pair. -/
theorem five (tf : TriangleFreeOn G Y) (a : AlphaTwo G Y) : count Y ≤ 5 := by
  by_cases big : 6 ≤ count Y
  case neg => omega
  obtain ⟨v,hv⟩ := exists_mem (Y := Y) (by omega)
  let N := Nbr G Y v
  let R := Minus (Minus Y N) (fun x => x = v)
  have n2 : count N ≤ 2 := a N (fun _ h => h.1)
    (fun x y hx hy xy => tf v x y hv hx.1 hy.1 ⟨hx.2,xy,G.symm hy.2⟩)
  have r3 : 3 ≤ count R := by
    have h := size_diff (Y := Y) (A := N) (fun _ h => h.1)
    have hv' : Minus Y N v := ⟨hv,fun e => G.loopless _ e.2⟩
    have e := size_diff (Y := Minus Y N) (A := fun x => x = v) (fun _ eq => eq.symm ▸ hv')
    rw [count_singleton] at e
    unfold R
    omega
  obtain ⟨A,sa,ind,na⟩ := pair_triangleFree
    (G := G) (fun x y z hx hy hz => tf x y z hx.1.1 hy.1.1 hz.1.1) r3
  let B := fun t => A t ∨ t = v
  have lt := count_lt (S := A) (T := B) (fun _ h => .inl h) (v := v) (.inr rfl)
    (fun h => (sa _ h).2 rfl)
  have le := a B (fun _ h => h.elim (fun hx => (sa _ hx).1.1) (fun e => e.symm ▸ hv)) (by
    rintro _ _ (hx|rfl) (hy|rfl) e
    · exact ind _ _ hx hy e
    · exact (sa _ hx).1.2 ⟨(sa _ hx).1.1,G.symm e⟩
    · exact (sa _ hy).1.2 ⟨(sa _ hy).1.1,e⟩
    · exact G.loopless _ e)
  omega

theorem extend_three (ind : Independent G A) (three : Three G (Minus Y A)) : Four G Y := by
  obtain ⟨c,ok⟩ := three
  refine ⟨fun x => if A x then 3 else (c x).castSucc,?_⟩
  intro x y e eq
  by_cases ax : A x <;> by_cases ay : A y
  · exact ind x y ax ay e.1.1
  · exact notThree _ (by simpa only [ax,ay,if_true,if_false] using eq)
  · exact notThree _ (by simpa only [ax,ay,if_true,if_false] using eq.symm)
  · simp only [ax,ay,if_false] at eq
    exact ok _ _ ⟨e.2.1,ax⟩ ⟨e.2.2,ay⟩ e.1.1 (Fin.ext (congrArg (@Fin.val 4) eq))

theorem five_three (hk : K4Free G) (h : count Y ≤ 5) : Three G Y := by
  rcases classify hk (show count Y ≤ 6 by omega) with three | ⟨v,hv,n,_⟩
  · exact three
  have := count_lt (S := Nbr G Y v) (T := Y) (fun _ e => e.1) hv (fun e => G.loopless _ e.2)
  omega

end Small
open Small

/-- If there is an independent triple, remove it. Otherwise each neighbourhood
    has order at most five by R(3,3). A universal pivot on six remaining
    vertices would then form an independent triple with the two removed. -/
theorem four_eight {G : Host} {Y : Set67} (hk : K4Free G) (h : count Y ≤ 8) : Four G Y := by
  by_cases six : count Y ≤ 6
  · obtain ⟨c,hc,_⟩ := shade hk six
    exact ⟨c,fun _ _ e => hc _ _ e.2.1 e.2.2 e.1.1⟩
  by_cases big : ∃ A : Set67, (∀ t, A t → Y t) ∧ Independent G A ∧ 3 ≤ count A
  · obtain ⟨A,sa,ia,na⟩ := big
    exact extend_three ia (five_three hk (by have := size_diff sa; omega))
  have a : AlphaTwo G Y := by
    intro A sa ia
    have : ¬ 3 ≤ count A := fun g => big ⟨A,sa,ia,g⟩
    omega
  obtain ⟨x,hx⟩ := exists_mem (Y := Y) (by omega)
  have bound (v) : count (Nbr G Y v) ≤ 5 :=
    five (G := G) (Y := Nbr G Y v) (fun i j k hi hj hp => hk v i j k hi.2 hj.2 hp.2)
      (fun A sa ia => a A (fun t h => (sa t h).1) ia)
  obtain ⟨y,hy,ne,nonedge⟩ : ∃ y, Y y ∧ x ≠ y ∧ ¬ G.adj x y := by
    apply Classical.byContradiction
    intro no
    have hi := count_cover_le (S := Nbr G Y x) (T := fun t => t = x) (U := Y) (by
      intro t ht
      by_cases eq : t = x
      · exact .inr eq
      exact .inl ⟨ht,Classical.byContradiction (fun m => no ⟨t,ht,Ne.symm eq,m⟩)⟩)
    rw [count_singleton] at hi
    have := bound x
    omega
  obtain ⟨A,sa,ind,na⟩ := pair_set hx hy ne nonedge
  apply extend_three ind
  have nr := size_diff sa
  rcases classify hk (Y := Minus Y A) (by omega) with three|⟨v,hv,n,_⟩
  · exact three
  have off (t) (ht : A t) : ¬ G.adj v t := by
    intro e
    have lt := count_lt (S := Nbr G (Minus Y A) v) (T := Nbr G Y v) (fun _ h => ⟨h.1.1,h.2⟩)
      (v := t) ⟨sa _ ht,e⟩ (fun h => h.1.2 ht)
    have := bound v
    omega
  let B := fun t => A t ∨ t = v
  have lt := count_lt (S := A) (T := B) (fun _ h => .inl h) (v := v) (.inr rfl) hv.2
  have le := a B (fun _ h => h.elim (sa _) (fun e => e.symm ▸ hv.1)) (by
    rintro _ _ (ht|rfl) (hu|rfl) e
    · exact ind _ _ ht hu e
    · exact off _ ht (G.symm e)
    · exact off _ hu e
    · exact G.loopless _ e)
  omega

end Erdos151.Order67.Selection32
