import order67_lean.master.Width34
import order67_lean.master.NoPure

/-! Charge each outsider six units to its bare contacts. A saturated
eight-point fibre with a private point must have three multiple contacts.
Indeed a single private point can obstruct at most ten exchanges, since
a marked star would permit signing its spokes. -/
namespace Erdos151.Order67.Master
namespace FourLow
open Reduction Exterior41 LowerPrices Six
open scoped Classical
variable {G : Host} {I L U A B : Set67} {v i y p x : V}

structure Board (G : Host) (I L U : Set67) : Prop where
  ic : count I = 13
  lc : count L = 5
  uc : 33 ≤ count U
  ind : Independent G I
  sub : ∀ x, L x → I x
  dis : ∀ x, U x → ¬ I x
  miss : ∀ x, U x → ∀ y, L y → ¬ Reduction.Bare G y x

def pair (G : Host) (I U : Set67) (i : V) : Set67 :=
  fun x => fiber G U i x ∧ Six.hits G I x = 2

def good (G : Host) (I U : Set67) (i a : V) : Prop :=
  ∃ p, pair G I U i p ∧ Reduction.Bare G a p

def ready (G : Host) (I U : Set67) (i y : V) : Prop :=
  ∀ a, I a → a ≠ i → Reduction.Bare G a y → good G I U i a

private theorem bare_rev {x y : V} (e : Reduction.Bare G x y) : Reduction.Bare G y x :=
  ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩

private theorem indep_bare (G : Host) (v : V) : Independent G (Reduction.Bare G v) :=
  fun _ _ a b e => a.2 ⟨_,G.symm b.1,G.symm e⟩

private theorem joined (a : Independent G A) (u : Independent G B)
    (cross : ∀ y z, A y → B z → ¬ Reduction.Bare G y z) : Reduction.Safe G (fun z => A z ∨ B z) := by
  constructor
  · rintro i (ai|ui) j (aj|uj) l (al|ul) t
    · exact a i j ai aj t.1
    · exact a i j ai aj t.1
    · exact a l i al ai t.2.2
    · exact u j l uj ul t.2.1
    · exact a j l aj al t.2.1
    · exact u l i ul ui t.2.2
    · exact u i j ui uj t.1
    · exact u i j ui uj t.1
  · rintro i (ai|ui) j (aj|uj) e
    · exact a i j ai aj e.1
    · exact cross _ _ ai uj e
    · exact cross _ _ aj ui (bare_rev e)
    · exact u i j ui uj e.1

private theorem join {A U : Set67} (cap : Cap G)
    (a : Independent G A) (u : Independent G U) (dis : ∀ y, A y → ¬ U y)
    (cross : ∀ y z, A y → U z → ¬ Reduction.Bare G y z) : count A + count U ≤ 13 := by
  apply Nat.le_trans (count_disjoint_le (U := fun x => A x ∨ U x)
    (fun _ h => Or.inl h) (fun _ h => Or.inr h) dis)
  exact cap _ (joined a u cross)

private theorem countDiff (sub : ∀ i, L i → I i) :
    count L + count (fun i => I i ∧ ¬ L i) = count I :=
  Nat.le_antisymm (count_disjoint_le sub (fun _ a => a.1) (fun _ a b => b.2 a))
    (count_cover_le fun i a => by by_cases h : L i; exact Or.inl h; exact Or.inr ⟨a,h⟩)

private theorem missed (G : Host) (I L : Set67) (v : V)
    (low : ∀ y, L y → Reduction.Bare G v y ∧ Reduction.bareDegree G y ≤ 5) :
    66 ≤ count I + 4 * count L +
      count (fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Reduction.Bare G y x) := by
  let C := fun x => x ≠ v ∧ ∃ y, L y ∧ Reduction.Bare G y x
  let R := fun x => ¬ I x ∧ x ≠ v
  have a : count (fun _ : V => True) ≤ count I + count (fun x => ¬ I x) :=
    count_cover_le (fun x _ => Classical.em (I x))
  have b : count (fun x => ¬ I x) ≤ count (fun x => x = v) + count R :=
    count_cover_le fun x hx => by by_cases h : x = v; exact Or.inl h; exact Or.inr ⟨hx,h⟩
  have d : count R ≤ count C +
      count (fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Reduction.Bare G y x) := by
    apply count_cover_le
    intro x hx
    by_cases h : C x
    · exact Or.inl h
    exact Or.inr ⟨hx.1,hx.2,fun y ly e => h ⟨hx.2,y,ly,e⟩⟩
  have c : count C ≤ 4 * count L := by
    unfold count
    apply count_covered _ (fun y x => x ≠ v ∧ Reduction.Bare G y x)
    · rintro x ⟨ne,y,ly,e⟩
      exact ⟨y,by simp [ly],ne,e⟩
    · intro y m
      have ly : L y := by simpa using m
      have f := low y ly
      have lt : count (fun x => x ≠ v ∧ Reduction.Bare G y x) < Reduction.bareDegree G y :=
        count_lt (fun _ u => u.2) (bare_rev f.1) (fun u => u.1 rfl)
      omega
  rw [count_all] at a
  rw [count_singleton] at b
  omega

private theorem maxima (cap : Cap G) (ind : Independent G I) (sub : ∀ x, L x → I x)
    (ic : count I = 13) (lc : count L = 5) (dis : ∀ x, U x → ¬ I x)
    (miss : ∀ x, U x → ∀ y, L y → ¬ Reduction.Bare G y x) (a : I i) :
    count (fiber G U i) ≤ 8 ∧ count (priv G I U i) ≤ 1 := by
  have q : count L + count (fiber G U i) ≤ 13 := join cap
    (fun x y e f => ind x y (sub x e) (sub y f))
    (fun _ _ e f => indep_bare G i _ _ e.2 f.2)
    (fun y e f => dis y f.1 (sub y e)) (fun x y e f => miss y f.1 x e)
  let A := fun z => I z ∧ z ≠ i
  have p : count A + count (priv G I U i) ≤ 13 := join cap
    (fun x y e f => ind x y e.1 f.1)
    (fun _ _ e f => indep_bare G i _ _ e.1.2 f.1.2)
    (fun j e f => dis j f.1.1 e.1) (by
      intro j y e f jy
      have lt : count (fun z => z = i) < Six.hits G I y :=
        count_lt (fun z eq => eq.symm ▸ (show I i ∧ Reduction.Bare G i y from ⟨a,f.1.2⟩))
          (v := j) ⟨e.1,jy⟩ e.2
      rw [count_singleton,f.2] at lt
      omega)
  have r : count (fun z => z = i) + count A = count I :=
    countDiff (fun _ eq => eq.symm ▸ a)
  rw [count_singleton] at r
  omega

def protectedBy (G : Host) (I U : Set67) (i p : V) : Set67 :=
  fun y => U y ∧ G.adj p y ∧ (Reduction.Bare G p y ∨ ∃ a, (I a ∧ a ≠ i) ∧ G.adj a p ∧ G.adj a y)

private theorem protected_bound (s : Board G I L U) (h4 : K4Free G) (cap : Cap G)
    (stop : NoSigning G) (hi : I i ∧ ¬ L i) (hp : priv G I U i p) : count (protectedBy G I U i p) ≤ 10 := by
  let Z := protectedBy G I U i p
  change count Z ≤ 10
  by_cases near : ∃ a, (I a ∧ a ≠ i) ∧ G.adj a p
  · obtain ⟨a,⟨ha,ne⟩,ap⟩ := near

    let Y := fun y => G.adj p y ∧ y ≠ i
    let W := fun y => Y y ∧ y ≠ a
    have lt : count Y < degree G p :=
      count_lt (fun _ h => h.1) (v := i) (G.symm hp.1.2.1) (fun h => h.2 rfl)
    have ltw : count W < count Y :=
      count_lt (fun _ h => h.1) (v := a) ⟨G.symm ap,ne⟩ (fun h => h.2 rfl)
    have sub : ∀ y, Z y → W y := fun y h =>
      ⟨⟨h.2.1,fun e => s.dis y h.1 (e.symm ▸ hi.1)⟩,fun e => s.dis y h.1 (e.symm ▸ ha)⟩
    have top := degree_le h4 cap p
    apply Nat.le_of_not_gt
    intro big
    have eq : ∀ y, W y → Z y := by
      intro y e
      apply Classical.byContradiction
      intro no
      have := count_lt sub e no
      omega
    have all (y : V) (py : (marked G).adj p y) (ya : y ≠ a) : G.adj a y := by
      have yi : y ≠ i := fun e => (bare_rev hp.1.2).2 (e ▸ py.2)
      have z := eq y ⟨⟨py.1,yi⟩,ya⟩
      obtain ⟨t,⟨ht,ti⟩,tp,ty⟩ := z.2.2.resolve_left (fun b => b.2 py.2)
      by_cases ta : t = a
      · exact ta ▸ ty
      exact (s.dis t (eq t ⟨⟨G.symm tp,ti⟩,ta⟩).1 ht).elim
    have edge : (marked G).adj p a := by
      refine ⟨G.symm ap,?_⟩
      apply Classical.byContradiction
      intro off
      have more : count (fun t => t = i) < Six.hits G I p :=
        count_lt (fun t e => e.symm ▸ (show I i ∧ Reduction.Bare G i p from ⟨hi.1,hp.1.2⟩))
          (v := a) ⟨ha,bare_rev ⟨G.symm ap,off⟩⟩ ne
      rw [count_singleton,hp.2] at more
      omega
    apply sign_link stop ⟨a,edge⟩ (fun y => decide (y = a))
    intro y z py pz yz same
    have iff : y = a ↔ z = a := by simpa using same
    by_cases e : y = a
    · exact G.loopless _ ((e.trans (iff.mp e).symm) ▸ yz)
    exact h4 p a y z (G.symm ap) py.1 pz.1
      ⟨all y py e,yz,G.symm (all z pz (fun t => e (iff.mpr t)))⟩
  · have bare : ∀ z, Z z → Reduction.Bare G p z := fun _ h => h.2.2.resolve_right
      (fun ⟨a,e,f,_⟩ => near ⟨a,e,f⟩)
    have ind : Independent G Z :=
      fun x y hx hy => indep_bare G p x y (bare x hx) (bare y hy)
    have left : Independent G L := fun x y a b => s.ind x y (s.sub x a) (s.sub y b)
    have bound := join cap left ind (fun y l z => s.dis y z.1 (s.sub y l))
      (fun a z l h => s.miss z h.1 a l)
    rw [s.lc] at bound
    omega

/-- The eight neighbours of i in U already reach the cap with L.
Every other high anchor must therefore have a bare edge to this fibre. -/
private theorem double (s : Board G I L U) (cap : Cap G) (full : count (fiber G U i) = 8) {a : V}
    (ha : I a ∧ ¬ L a) : ∃ x, fiber G U i x ∧ Reduction.Bare G a x := by
  apply Classical.byContradiction
  intro none
  let M := fun x => L x ∨ x = a
  have sub : ∀ x, M x → I x := fun x h => h.elim (s.sub x) (fun e => e.symm ▸ ha.1)
  have card : count L < count M := count_lt (fun _ h => .inl h) (.inr rfl : M a) ha.2
  have bound : count M + count (fiber G U i) ≤ 13 := by
    apply join cap (fun x z h k => s.ind x z (sub x h) (sub z k))
      (fun _ _ h k => indep_bare G i _ _ h.2 k.2) (fun _ h k => s.dis _ k.1 (sub _ h))
    rintro x z (lx|rfl) hz
    · exact s.miss z hz.1 x lx
    · exact fun e => none ⟨z,hz,e⟩
  rw [full] at bound
  rw [s.lc] at card
  omega


private theorem solitary (hi : I i ∧ ¬ L i)
    (hp : fiber G U i p) :
    count (fun a => (I a ∧ a ≠ i) ∧ Reduction.Bare G a p) < Six.hits G I p :=
  count_lt (fun _ h => ⟨h.1.1,h.2⟩) (v := i) ⟨hi.1,hp.2⟩ (fun h => h.1.2 rfl)

/-- Replace every anchor touching y by an exact double contact with i. -/
private theorem replaceAnchors (s : Board G I L U) (hi : I i ∧ ¬ L i)
    (one : count (priv G I U i) = 1) (ok : ready G I U i y) :
    ∃ A B : Set67, 13 ≤ count A + count B ∧
      (∀ a, A a → (I a ∧ a ≠ i) ∧ ¬ Reduction.Bare G a y) ∧
      (∀ p, B p → fiber G U i p ∧ (G.adj y p → priv G I U i p)) ∧
      (∀ a p, A a → B p → ¬ Reduction.Bare G a p) := by
  let R := fun a => I a ∧ a ≠ i
  let T := fun a => R a ∧ Reduction.Bare G a y
  let A := fun a => R a ∧ ¬ Reduction.Bare G a y
  let D := fun p => pair G I U i p ∧ ∃ a, T a ∧ Reduction.Bare G a p
  let B := fun p => priv G I U i p ∨ D p
  have cover : count T ≤ 1 * count D := by
    unfold count
    apply count_covered _ (fun p a => R a ∧ Reduction.Bare G a p)
    · intro a h
      obtain ⟨p,hp,ap⟩ := ok a h.1.1 h.1.2 h.2
      have dp : D p := ⟨hp,a,h,ap⟩
      exact ⟨p,by simp [dp],h.1,ap⟩
    intro p e
    have dp : D p := by simpa using e
    have h := solitary hi dp.1.1
    have := dp.1.2
    unfold R
    omega
  have len (p : V) (dp : D p) :
      count (fun a => R a ∧ Reduction.Bare G a p) = 1 ∧ Six.hits G I p = 2 := by
    obtain ⟨a,t,e⟩ := dp.2
    have lo : count (fun z => z = a) ≤ count (fun z => R z ∧ Reduction.Bare G z p) := by
      apply count_mono
      rintro z rfl
      exact ⟨t.1,e⟩
    rw [count_singleton] at lo
    have h := solitary hi dp.1.1
    have := dp.1.2
    unfold R at *
    omega
  have put : count (priv G I U i) + count D ≤ count B :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun p h d => by have := (len p d).2; have := h.2; omega)
  have take : count I ≤ count (fun x => x = i) + count R := by
    apply count_cover_le
    intro a h
    exact (Classical.em (a = i)).imp_right fun n => ⟨h,n⟩
  have take' : count R ≤ count T + count A := by
    apply count_cover_le
    intro a h
    exact (Classical.em (Reduction.Bare G a y)).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  rw [one] at put
  rw [s.ic,count_singleton] at take
  refine ⟨A,B,by omega,fun _ h => h,?_,?_⟩
  · rintro p (h|d)
    · exact ⟨h.1,fun _ => h⟩
    · obtain ⟨a,t,e⟩ := d.2
      exact ⟨d.1.1,fun py => (e.2 ⟨y,G.symm t.2.1,py⟩).elim⟩
  · rintro a p h (k|d) ap
    · have pos : count (fun z => z = a) ≤ count (fun z => R z ∧ Reduction.Bare G z p) := by
        apply count_mono
        rintro z rfl
        exact ⟨h.1,ap⟩
      rw [count_singleton] at pos
      have := solitary hi k.1
      have := k.2
      unfold R at *
      omega
    · obtain ⟨b,t,e⟩ := d.2
      have lt : count (fun z => z = b) < count (fun z => R z ∧ Reduction.Bare G z p) := by
        apply count_lt (S := fun z => z = b) _ (v := a) ⟨h.1,ap⟩ (fun eq => h.2 (eq.symm ▸ t.2))
        rintro z rfl
        exact ⟨t.1,e⟩
      rw [count_singleton,(len p d).1] at lt
      omega

private theorem insertSafe (safe : Reduction.Safe G A) (off : ∀ x, A x → ¬ Reduction.Bare G y x)
    (clear : ∀ x z, A x → A z → G.adj y x → G.adj y z → ¬ G.adj x z) :
    Reduction.Safe G (fun z => A z ∨ z = y) := by
  constructor
  · rintro i (a|rfl) j (b|rfl) l (c|rfl) t
    · exact safe.1 i a j b l c t
    · exact clear i j a b t.2.2 (G.symm t.2.1) t.1
    · exact clear l i c a t.2.1 (G.symm t.1) t.2.2
    · exact G.loopless _ t.2.1
    · exact clear j l b c t.1 (G.symm t.2.2) t.2.1
    · exact G.loopless _ t.2.2
    · exact G.loopless _ t.1
    · exact G.loopless _ t.1
  · rintro i (a|rfl) j (b|rfl) e
    · exact safe.2 i a j b e
    · exact off i a (bare_rev e)
    · exact off j b e
    · exact G.loopless _ e.1

/-- If no private neighbour obstructs y, insertion after the replacements
gives a safe set of size at least fourteen. -/
private theorem cover (s : Board G I L U) (cap : Cap G) (hi : I i ∧ ¬ L i)
    (one : count (priv G I U i) = 1) (ok : ready G I U i y) (hy : U y) (miss : ¬ Reduction.Bare G i y) :
    ∃ p, priv G I U i p ∧ protectedBy G I U i p y := by
  apply Classical.byContradiction
  intro none
  obtain ⟨A,B,size,sa,sb,cross⟩ := replaceAnchors s hi one ok
  have left : Independent G A :=
    fun x z a b => s.ind x z (sa x a).1.1 (sa z b).1.1
  have right : Independent G B :=
    fun x z a b => indep_bare G i x z (sb x a).1.2 (sb z b).1.2
  let C := fun x => A x ∨ B x
  have total : count A + count B ≤ count C :=
    count_disjoint_le (fun _ a => .inl a) (fun _ b => .inr b)
      (fun x a b => s.dis x (sb x b).1.1 (sa x a).1.1)
  have more : count C < count (fun x => C x ∨ x = y) := by
    apply count_lt (fun _ h => .inl h) (.inr rfl)
    exact fun h => h.elim (fun a => s.dis y hy (sa y a).1.1)
      (fun b => miss (sb y b).1.2)
  have off : ∀ x, C x → ¬ Reduction.Bare G y x := by
    rintro x (a|b) e
    · exact (sa x a).2 (bare_rev e)
    · exact none ⟨x,(sb x b).2 e.1,hy,G.symm e.1,.inl (bare_rev e)⟩
  have avoid (x z : V) (a : A x) (b : B z) (yx : G.adj y x) (yz : G.adj y z) (xz : G.adj x z) : False :=
    none ⟨z,(sb z b).2 yz,hy,G.symm yz,.inr ⟨x,(sa x a).1,xz,G.symm yx⟩⟩
  have safe : Reduction.Safe G (fun x => C x ∨ x = y) := by
    apply insertSafe (joined left right cross) off
    rintro x z (a|b) (c|d) yx yz xz
    · exact left x z a c xz
    · exact avoid x z a d yx yz xz
    · exact avoid z x c b yz yx (G.symm xz)
    · exact right x z b d xz
  exact Nat.not_lt_of_ge (cap _ safe) (Nat.lt_of_le_of_lt (Nat.le_trans size total) more)


/-- At least three other anchors must lack exact doubles with i. Otherwise
eight points lie in its fibre, at most fourteen hit one of the two missing
anchors outside that fibre, and at most ten more can obstruct the exchange. -/
private theorem fewPairs (s : Board G I L U) (k : K4Free G) (cap : Cap G)
    (stop : NoSigning G) (hi : I i ∧ ¬ L i) (one : count (priv G I U i) = 1)
    (full : count (fiber G U i) = 8) : count (pair G I U i) ≤ 4 := by
  let Q := fun a => (I a ∧ ¬ L a) ∧ a ≠ i ∧ ¬ good G I U i a
  let R := fun y => U y ∧ ¬ Reduction.Bare G i y
  let W := fun y => R y ∧ ready G I U i y
  let X := fun y => R y ∧ ¬ ready G I U i y
  have out : count U ≤ count (fiber G U i) + count R := by
    apply count_cover_le
    intro y h
    exact (Classical.em (Reduction.Bare G i y)).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  have both : count R ≤ count W + count X := by
    apply count_cover_le
    intro y h
    exact (Classical.em (ready G I U i y)).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  have small : count W ≤ 10 * count (priv G I U i) := by
    unfold count
    apply count_covered _ (protectedBy G I U i)
    · intro y hy
      obtain ⟨p,hp,t⟩ := cover s cap hi one hy.2 hy.1.1 hy.1.2
      exact ⟨p,by simp [hp],t⟩
    intro p h
    exact protected_bound s k cap stop hi (by simpa using h)
  have many : count X ≤ 7 * count Q := by
    unfold count
    apply count_covered _ (fun a y => R y ∧ Reduction.Bare G a y)
    · intro y hy
      apply Classical.byContradiction
      intro no
      apply hy.2
      intro a ia ne ay
      apply Classical.byContradiction
      intro bad
      have qa : Q a := ⟨⟨ia,fun la => s.miss y hy.1.1 a la ay⟩,ne,bad⟩
      exact no ⟨a,by simp [qa],hy.1,ay⟩
    intro a ha
    have q : Q a := by simpa using ha
    obtain ⟨z,hz,az⟩ := double s cap full q.1
    have lt : count (fun y => R y ∧ Reduction.Bare G a y) < count (fiber G U a) :=
      count_lt (fun _ h => ⟨h.1.1,h.2⟩) (show fiber G U a z from ⟨hz.1,az⟩)
        (fun h => h.1.2 hz.2)
    have := (maxima cap s.ind s.sub s.ic s.lc s.dis s.miss q.1.1).1
    omega
  have q3 : 3 ≤ count Q := by have := s.uc; omega
  let A := fun a => L a ∨ Q a
  let B := fun p => priv G I U i p ∨ pair G I U i p
  have ac : count L + count Q ≤ count A :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h) (fun _ h q => q.1.2 h)
  have bc : count (priv G I U i) + count (pair G I U i) ≤ count B :=
    count_disjoint_le (fun _ h => .inl h) (fun _ h => .inr h)
      (fun _ h t => by have := h.2; have := t.2; omega)
  have sub (a) (h : A a) : I a := h.elim (s.sub a) (fun q => q.1.1)
  have inc (p) (h : B p) : fiber G U i p := h.elim And.left And.left
  have ab : count A + count B ≤ 13 := by
    apply join cap (fun a b h t => s.ind a b (sub a h) (sub b t))
      (fun y z h t => indep_bare G i y z (inc y h).2 (inc z t).2)
      (fun a h t => s.dis a (inc a t).1 (sub a h))
    rintro a p (la|qa) t ap
    · exact s.miss p (inc p t).1 a la ap
    rcases t with pp|dp
    · have lt : count (fun z => z = i) < Six.hits G I p :=
        count_lt (fun _ e => e.symm ▸ (show I i ∧ Reduction.Bare G i p from ⟨hi.1,pp.1.2⟩))
          (v := a) ⟨qa.1.1,ap⟩ qa.2.1
      rw [count_singleton,pp.2] at lt
      omega
    · exact qa.2.2 ⟨p,dp,ap⟩
  have := s.lc
  omega

private noncomputable def weight (G : Host) (I U : Set67) (i x : V) : Int :=
  keep (I i ∧ fiber G U i x) 2 + keep (I i ∧ priv G I U i x) 4 +
    keep (I i ∧ pair G I U i x) 1

private theorem row (s : Board G I L U) (k : K4Free G) (cap : Cap G)
    (stop : NoSigning G) (i : V) :
    Exterior41.total (weight G I U i) ≤ keep (I i ∧ ¬ L i) 24 := by
  by_cases h : I i
  case neg =>
    change Exterior41.total (fun x => weight G I U i x) ≤ _
    simp [weight,keep,h]
  have eq : Exterior41.total (weight G I U i) =
      (count (fiber G U i) : Int) * 2 + count (priv G I U i) * 4 +
        count (pair G I U i) * 1 := by
    unfold weight
    simp only [h,true_and,total_add,total_keep]
  rw [eq]
  by_cases l : L i
  · have z : ∀ y, ¬ fiber G U i y := fun y t => s.miss y t.1 i l t.2
    rw [count_empty z,count_empty (fun y t => z y t.1),count_empty (fun y t => z y t.1)]
    simp [keep,l]
  rw [keep,if_pos (show I i ∧ ¬ L i from ⟨h,l⟩)]
  have mx := maxima cap s.ind s.sub s.ic s.lc s.dis s.miss h
  have dis : count (priv G I U i) + count (pair G I U i) ≤ count (fiber G U i) :=
    count_disjoint_le (fun _ t => t.1) (fun _ t => t.1)
      (fun _ a b => by have := a.2; have := b.2; omega)
  by_cases one : count (priv G I U i) = 1
  · by_cases full : count (fiber G U i) = 8
    · have := fewPairs s k cap stop ⟨h,l⟩ one full
      omega
    omega
  omega

private theorem column (s : Board G I L U) (cap : Cap G) (x : V) :
    keep (U x) 6 ≤ Exterior41.total (fun i => weight G I U i x) := by
  by_cases a : U x
  case neg => simp [weight,fiber,priv,pair,keep,a]
  have pos : 1 ≤ Six.hits G I x := by
    apply Nat.le_of_not_gt
    intro small
    have le : count I + count (fun y => y = x) ≤ 13 := by
      apply join (U := fun y => y = x) cap s.ind (by rintro _ _ rfl rfl; exact G.loopless _)
        (fun y iy e => s.dis x a (e ▸ iy))
      intro i z hi e ix
      subst z
      have b : count (fun y => y = i) ≤ Six.hits G I x :=
        count_mono (fun _ e => e.symm ▸ (show I i ∧ Reduction.Bare G i x from ⟨hi,ix⟩))
      rw [count_singleton] at b
      omega
    rw [count_singleton,s.ic] at le
    omega
  have z : count (fun _ : V => False) = 0 := count_empty (by simp)
  by_cases b : Six.hits G I x = 1
  · unfold Six.hits at b
    simp only [weight,priv,pair,fiber,a,true_and,total_add,total_keep,
      Six.hits,b,and_true]
    simp [keep]
  by_cases c : Six.hits G I x = 2
  · unfold Six.hits at c
    simp only [weight,priv,pair,fiber,a,true_and,total_add,total_keep,
      Six.hits,c,and_true]
    simp [keep,z]
  simp only [weight,priv,pair,fiber,a,true_and,b,c,and_false,total_add,total_keep,z]
  rw [keep,if_pos True.intro]
  change (6 : Int) ≤ (Six.hits G I x : Int) * 2 + (0 : Int) * 4 + (0 : Int) * 1
  omega

theorem impossible (s : Board G I L U) (k : K4Free G) (cap : Cap G)
    (stop : NoSigning G) : False := by
  have lo := Exterior41.total_le (column s cap)
  have hi := Exterior41.total_le (row s k cap stop)
  rw [total_keep,← transpose (weight G I U)] at lo
  rw [total_keep] at hi
  have diff : count L + count (fun x => I x ∧ ¬ L x) = count I := countDiff s.sub
  rw [s.ic,s.lc] at diff
  have eight : count (fun x => I x ∧ ¬ L x) = 8 := by omega
  rw [eight] at hi
  have := s.uc
  omega

theorem excludes (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (v : V)
    (b : Reduction.bareDegree G v = 13) (low : Reduction.bareDegree G v - highBare G v = 5) : False := by
  let I := Reduction.Bare G v
  let L := fun y => Reduction.Bare G v y ∧ ¬ 6 ≤ Reduction.bareDegree G y
  let U := fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Reduction.Bare G y x
  have ic : count I = 13 := b
  have lc : count L = 5 := by
    have lc : highBare G v + count L = Reduction.bareDegree G v :=
      Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
        (fun _ e l => l.2 e.2)) (count_cover_le fun y e => by
          by_cases a : 6 ≤ Reduction.bareDegree G y
          · exact Or.inl ⟨e,a⟩
          exact Or.inr ⟨e,a⟩)
    omega
  have us : 66 ≤ count I + 4 * count L + count U :=
    missed G I L v (fun _ e => ⟨e.1,Nat.le_of_not_gt e.2⟩)
  exact impossible (I := I) (L := L) (U := U)
    ⟨ic,lc,by omega,indep_bare G v,fun _ e => e.1,fun _ e => e.1,fun _ e => e.2.2⟩ k cap stop

end FourLow

open Reduction Exterior41 LowerPrices

/-- A degree-thirteen pure root has at most four low neighbours. -/
theorem fourLow {G : Host} (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (v : V)
    (_pure : degree G v = Reduction.bareDegree G v) (b : Reduction.bareDegree G v = 13) :
    Reduction.bareDegree G v - highBare G v ≤ 4 := by
  have ret : Retains G v 0 :=
    ⟨fun _ => False,count_empty (by simp),fun _ h => h.elim,fun _ _ h => h.elim⟩
  have bound := (Anchors.eleven_thirteen k cap ret (by omega)).2 (by omega)
  apply Nat.le_of_not_gt
  intro bad
  exact FourLow.excludes k cap stop v b (by omega)

end Erdos151.Order67.Master
