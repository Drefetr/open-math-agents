import order67_lean.lowerprices.Application

/-! Six low bare neighbours at a pure twelve force exact counts in the
remaining six neighbourhoods. Their private pairs cannot cover the outsiders. -/
namespace Erdos151.Order67.Master
namespace Six
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {I L U A B : Set67} {v i y p x : V}

noncomputable def hits (G : Host) (I : Set67) (x : V) := count fun a => I a ∧ Bare G a x
def fiber (G : Host) (U : Set67) (i : V) : Set67 := fun x => U x ∧ Bare G i x
def priv (G : Host) (I U : Set67) (i : V) : Set67 :=
  fun x => fiber G U i x ∧ hits G I x = 1

structure Six (G : Host) (I L U : Set67) : Prop where
  ic : count I = 12
  lc : count L = 6
  uc : count U = 30
  ind : Independent G I
  sub : ∀ x, L x → I x
  dis : ∀ x, U x → ¬ I x
  miss : ∀ x, U x → ∀ y, L y → ¬ Bare G y x
  seven : ∀ i, I i ∧ ¬ L i → count (fiber G U i) = 7
  single : ∀ i, I i ∧ ¬ L i → count (priv G I U i) = 2
  twice : ∀ x, U x → hits G I x ≤ 2

private theorem bare_rev {x y : V} (e : Bare G x y) : Bare G y x :=
  ⟨G.symm e.1,fun ⟨z,a,b⟩ => e.2 ⟨z,b,a⟩⟩

private theorem indep_bare (G : Host) (v : V) : Independent G (Bare G v) :=
  fun _ _ a b e => a.2 ⟨_,G.symm b.1,G.symm e⟩

private theorem joined (a : Independent G A) (u : Independent G B)
    (cross : ∀ y z, A y → B z → ¬ Bare G y z) : Safe G (fun z => A z ∨ B z) := by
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
    (cross : ∀ y z, A y → U z → ¬ Bare G y z) : count A + count U ≤ 13 := by
  apply Nat.le_trans (count_disjoint_le (U := fun x => A x ∨ U x)
    (fun _ h => Or.inl h) (fun _ h => Or.inr h) dis)
  exact cap _ (joined a u cross)

private theorem countDiff (sub : ∀ i, L i → I i) :
    count L + count (fun i => I i ∧ ¬ L i) = count I :=
  Nat.le_antisymm (count_disjoint_le sub (fun _ a => a.1) (fun _ a b => b.2 a))
    (count_cover_le fun i a => by by_cases h : L i; exact Or.inl h; exact Or.inr ⟨a,h⟩)

private theorem missed (G : Host) (I L : Set67) (v : V)
    (low : ∀ y, L y → Bare G v y ∧ bareDegree G y ≤ 5) :
    66 ≤ count I + 4 * count L +
      count (fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Bare G y x) := by
  let C := fun x => x ≠ v ∧ ∃ y, L y ∧ Bare G y x
  let R := fun x => ¬ I x ∧ x ≠ v
  have a : count (fun _ : V => True) ≤ count I + count (fun x => ¬ I x) :=
    count_cover_le (fun x _ => Classical.em (I x))
  have b : count (fun x => ¬ I x) ≤ count (fun x => x = v) + count R :=
    count_cover_le fun x hx => by by_cases h : x = v; exact Or.inl h; exact Or.inr ⟨hx,h⟩
  have d : count R ≤ count C +
      count (fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Bare G y x) := by
    apply count_cover_le
    intro x hx
    by_cases h : C x
    · exact Or.inl h
    exact Or.inr ⟨hx.1,hx.2,fun y ly e => h ⟨hx.2,y,ly,e⟩⟩
  have c : count C ≤ 4 * count L := by
    unfold count
    apply count_covered _ (fun y x => x ≠ v ∧ Bare G y x)
    · rintro x ⟨ne,y,ly,e⟩
      exact ⟨y,by simp [ly],ne,e⟩
    · intro y m
      have ly : L y := by simpa using m
      have f := low y ly
      have lt : count (fun x => x ≠ v ∧ Bare G y x) < bareDegree G y :=
        count_lt (fun _ u => u.2) (bare_rev f.1) (fun u => u.1 rfl)
      omega
  rw [count_all] at a
  rw [count_singleton] at b
  omega

private theorem anchor (pure : degree G v = bareDegree G v) (a : G.adj v x) :
    Bare G v x := by
  have z : degree (marked G) v = 0 := by have := degree_split G v; omega
  refine ⟨a,fun h => ?_⟩
  have := WitnessCore.support_iff_degree_pos.mp (show WitnessCore.support (marked G) v from ⟨x,a,h⟩)
  omega

private theorem saturation {f g : V → Int} (a : ∀ i, f i ≤ g i)
    (b : Exterior41.total g ≤ Exterior41.total f) (i : V) : f i = g i := by
  have n := a i
  apply Classical.byContradiction
  intro ne
  have step : ∀ y, f y + keep (y = i) 1 ≤ g y := by
    intro y
    by_cases e : y = i
    · subst y
      simp [keep]
      omega
    simp [keep,e,a y]
  have := Exterior41.total_le step
  rw [total_add,indicator,count_singleton] at this
  omega

private theorem maxima (cap : Cap G) (ind : Independent G I) (sub : ∀ x, L x → I x)
    (ic : count I = 12) (lc : count L = 6) (dis : ∀ x, U x → ¬ I x)
    (miss : ∀ x, U x → ∀ y, L y → ¬ Bare G y x) (a : I i) :
    count (fiber G U i) ≤ 7 ∧ count (priv G I U i) ≤ 2 := by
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
      have lt : count (fun z => z = i) < hits G I y :=
        count_lt (fun z eq => eq.symm ▸ (show I i ∧ Bare G i y from ⟨a,f.1.2⟩))
          (v := j) ⟨e.1,jy⟩ e.2
      rw [count_singleton,f.2] at lt
      omega)
  have r : count (fun z => z = i) + count A = count I :=
    countDiff (fun _ eq => eq.symm ▸ a)
  rw [count_singleton] at r
  omega

private noncomputable def wt (G : Host) (I U : Set67) (i x : V) : Int :=
  keep (I i ∧ fiber G U i x) 1 + keep (I i ∧ priv G I U i x) 1

private theorem row (G : Host) (U : Set67) (a : I i) :
    Exterior41.total (wt G I U i) =
      (count (fiber G U i) : Int) + count (priv G I U i) := by
  unfold wt
  simp only [a,true_and,total_add,indicator]

private theorem column (G : Host) (I : Set67) (a : U x) :
    Exterior41.total (fun i => wt G I U i x) =
      (hits G I x : Int) + keep (hits G I x = 1) 1 := by
  by_cases e : hits G I x = 1
  · have t := e
    unfold hits at t
    simp only [wt,fiber,priv,a,true_and,e,and_true,total_add,indicator,t]
    simp [keep]
  · simp only [wt,priv,fiber,a,true_and,e,and_false,total_add,indicator]
    simp [keep,hits,count_empty (S := fun _ : V => False) (by simp)]

private theorem equality (h4 : K4Free G) (cap : Cap G) {v : V} (d : degree G v = 12)
    (b : bareDegree G v = 12) (t : highBare G v = 6) : ∃ I L U : Set67, Six G I L U := by
  let I := Bare G v
  let L := fun y => Bare G v y ∧ ¬ 6 ≤ bareDegree G y
  let U := fun x => ¬ I x ∧ x ≠ v ∧ ∀ y, L y → ¬ Bare G y x
  let Z := fun x => U x ∧ hits G I x = 0
  have ic : count I = 12 := b
  have lc : count L = 6 := by
    have lc : highBare G v + count L = bareDegree G v :=
      Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
        (fun _ e l => l.2 e.2)) (count_cover_le fun y e => by
          by_cases a : 6 ≤ bareDegree G y
          · exact Or.inl ⟨e,a⟩
          exact Or.inr ⟨e,a⟩)
    omega
  have ind : Independent G I := indep_bare G v
  have sub : ∀ x, L x → I x := fun _ e => e.1
  have dis : ∀ x, U x → ¬ I x := fun _ e => e.1
  have miss : ∀ x, U x → ∀ y, L y → ¬ Bare G y x := fun _ e => e.2.2
  have us : 66 ≤ count I + 4 * count L + count U :=
    missed G I L v (fun _ e => ⟨e.1,Nat.le_of_not_gt e.2⟩)
  have zs : count Z ≤ noContact G v := by
    apply count_mono
    rintro x ⟨u,z⟩
    refine ⟨u.2.1,fun e => u.1 (anchor (d.trans b.symm) e),?_⟩
    rintro ⟨y,e,f⟩
    have one : count (fun i => i = y) ≤ hits G I x :=
      count_mono (fun i eq => eq.symm ▸ (show I y ∧ Bare G y x from ⟨e,f⟩))
    rw [count_singleton,z] at one
    omega
  have z0 := Pure.zero12 h4 cap b
  have mx := fun i => maxima cap ind sub ic lc dis miss (i := i)
  have upper : ∀ i, Exterior41.total (wt G I U i) ≤ keep (I i ∧ ¬ L i) 9 := by
    intro i
    by_cases e : I i
    · rw [row G U e]
      by_cases f : L i
      · have z : ∀ y, ¬ fiber G U i y := fun y h => miss y h.1 i f h.2
        rw [count_empty z,count_empty (fun y h => z y h.1)]
        simp [keep,f]
      have := mx i e
      simp [keep,e,f]
      omega
    change Exterior41.total (fun x => wt G I U i x) ≤ _
    simp [wt,keep,e]
  have lower : ∀ x, keep (U x) 2 - keep (Z x) 2 ≤
      Exterior41.total (fun i => wt G I U i x) := by
    intro x
    by_cases a : U x
    · rw [column G I a]
      simp only [Z,keep,a,true_and,if_true]
      split <;> split <;> omega
    simp [wt,priv,fiber,keep,a,Z]
  have lim := Exterior41.total_le upper
  have rev := Exterior41.total_le lower
  rw [total_sub,total_keep,total_keep,← transpose (wt G I U)] at rev
  rw [total_keep] at lim
  have diff : count L + count (fun x => I x ∧ ¬ L x) = count I := countDiff sub
  rw [ic,lc] at diff
  have six : count (fun x => I x ∧ ¬ L x) = 6 := by omega
  rw [six] at lim
  have us' : count U = 30 := by omega
  have both : ∀ i, I i ∧ ¬ L i → count (fiber G U i) = 7 ∧ count (priv G I U i) = 2 := by
    intro i e
    have sat := saturation upper (by rw [total_keep,six];omega) i
    rw [row G U e.1,keep,if_pos e] at sat
    have := mx i e.1
    omega
  refine ⟨I,L,U,ic,lc,us',ind,sub,dis,miss,fun i e => (both i e).1,fun i e => (both i e).2,?_⟩
  intro x a
  have sat := saturation lower (by rw [total_sub,total_keep,total_keep,← transpose (wt G I U)];omega) x
  rw [column G I a] at sat
  simp only [Z,keep,a,true_and,if_true] at sat
  split at sat <;> split at sat <;> omega

def protectedBy (G : Host) (I U : Set67) (i p : V) : Set67 :=
  fun y => U y ∧ G.adj p y ∧ (Bare G p y ∨ ∃ a, (I a ∧ a ≠ i) ∧ G.adj a p)

private theorem protected_bound (s : Six G I L U) (h4 : K4Free G) (cap : Cap G)
    (hi : I i ∧ ¬ L i) (hp : priv G I U i p) : count (protectedBy G I U i p) ≤ 11 := by
  let Z := protectedBy G I U i p
  change count Z ≤ 11
  by_cases near : ∃ a, (I a ∧ a ≠ i) ∧ G.adj a p
  · obtain ⟨a,⟨ha,ne⟩,ap⟩ := near
    let Y : Set67 := fun y => G.adj p y ∧ y ≠ i
    have first : count Z < count Y :=
      count_lt (fun y h => ⟨h.2.1,fun e => s.dis y h.1 (e.symm ▸ hi.1)⟩)
        (v := a) ⟨G.symm ap,ne⟩ (fun h => s.dis a h.1 ha)
    have second : count Y < degree G p :=
      count_lt (fun _ h => h.1) (v := i) (G.symm hp.1.2.1) (fun h => h.2 rfl)
    have := degree_le h4 cap p
    omega
  · have bare : ∀ z, Z z → Bare G p z := fun _ h => h.2.2.resolve_right near
    have ind : Independent G Z :=
      fun x y hx hy => indep_bare G p x y (bare x hx) (bare y hy)
    have left : Independent G L := fun x y a b => s.ind x y (s.sub x a) (s.sub y b)
    have bound := join cap left ind (fun y l z => s.dis y z.1 (s.sub y l))
      (fun a z l h => s.miss z h.1 a l)
    rw [s.lc] at bound
    omega

/-- The seven neighbours of i in U already reach the cap with L.
Every other high anchor must therefore have a bare edge to this fibre. -/
private theorem double (s : Six G I L U) (cap : Cap G) (hi : I i ∧ ¬ L i) {a : V}
    (ha : I a ∧ ¬ L a) : ∃ x, fiber G U i x ∧ Bare G a x := by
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
  rw [s.seven i hi] at bound
  rw [s.lc] at card
  omega

private theorem solitary (s : Six G I L U) (hi : I i ∧ ¬ L i)
    (hp : fiber G U i p) :
    count (fun a => (I a ∧ a ≠ i) ∧ Bare G a p) < hits G I p ∧
    hits G I p ≤ 2 :=
  ⟨count_lt (fun _ h => ⟨h.1.1,h.2⟩) (v := i) ⟨hi.1,hp.2⟩ (fun h => h.1.2 rfl),s.twice p hp.1⟩

/-- Remove the anchors with bare edges to y. Replace each by a shared
bare neighbour with i. These neighbours cannot see y, and each one
corresponds to only one removed anchor since no point has three hits. -/
private theorem replaceAnchors (s : Six G I L U) (cap : Cap G) (hi : I i ∧ ¬ L i) (hy : U y) :
    ∃ A B : Set67, 13 ≤ count A + count B ∧
      (∀ a, A a → (I a ∧ a ≠ i) ∧ ¬ Bare G a y) ∧
      (∀ p, B p → fiber G U i p ∧ (G.adj y p → priv G I U i p)) ∧
      (∀ a p, A a → B p → ¬ Bare G a p) := by
  let R := fun a => I a ∧ a ≠ i
  let T := fun a => R a ∧ Bare G a y
  let A := fun a => R a ∧ ¬ Bare G a y
  let D := fun p => fiber G U i p ∧ ∃ a, T a ∧ Bare G a p
  let B := fun p => priv G I U i p ∨ D p
  have cover : count T ≤ 1 * count D := by
    unfold count
    apply count_covered _ (fun p a => R a ∧ Bare G a p)
    · intro a h
      have al : ¬ L a := fun l => s.miss y hy a l h.2
      obtain ⟨p,hp,ap⟩ := double s cap hi ⟨h.1.1,al⟩
      have dp : D p := ⟨hp,a,h,ap⟩
      exact ⟨p,by simp [dp],h.1,ap⟩
    intro p e
    have dp : D p := by simpa using e
    have h := solitary s hi dp.1
    unfold R
    omega
  have len (p : V) (dp : D p) :
      count (fun a => R a ∧ Bare G a p) = 1 ∧ hits G I p = 2 := by
    obtain ⟨a,t,e⟩ := dp.2
    have lo : count (fun z => z = a) ≤ count (fun z => R z ∧ Bare G z p) := by
      apply count_mono
      rintro z rfl
      exact ⟨t.1,e⟩
    rw [count_singleton] at lo
    have h := solitary s hi dp.1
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
    exact (Classical.em (Bare G a y)).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  rw [s.single i hi] at put
  rw [s.ic,count_singleton] at take
  refine ⟨A,B,by omega,fun _ h => h,?_,?_⟩
  · rintro p (h|d)
    · exact ⟨h.1,fun _ => h⟩
    · obtain ⟨a,t,e⟩ := d.2
      exact ⟨d.1,fun py => (e.2 ⟨y,G.symm t.2.1,py⟩).elim⟩
  · rintro a p h (k|d) ap
    · have pos : count (fun z => z = a) ≤ count (fun z => R z ∧ Bare G z p) := by
        apply count_mono
        rintro z rfl
        exact ⟨h.1,ap⟩
      rw [count_singleton] at pos
      have := solitary s hi k.1
      have := k.2
      unfold R at *
      omega
    · obtain ⟨b,t,e⟩ := d.2
      have lt : count (fun z => z = b) < count (fun z => R z ∧ Bare G z p) := by
        apply count_lt (S := fun z => z = b) _ (v := a) ⟨h.1,ap⟩ (fun eq => h.2 (eq.symm ▸ t.2))
        rintro z rfl
        exact ⟨t.1,e⟩
      rw [count_singleton,(len p d).1] at lt
      omega

private theorem insertSafe (safe : Safe G A) (off : ∀ x, A x → ¬ Bare G y x)
    (clear : ∀ x z, A x → A z → G.adj y x → G.adj y z → ¬ G.adj x z) :
    Safe G (fun z => A z ∨ z = y) := by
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
private theorem cover (s : Six G I L U) (cap : Cap G) (hi : I i ∧ ¬ L i)
    (hy : U y) (miss : ¬ Bare G i y) :
    ∃ p, priv G I U i p ∧ protectedBy G I U i p y := by
  apply Classical.byContradiction
  intro none
  obtain ⟨A,B,size,sa,sb,cross⟩ := replaceAnchors s cap hi hy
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
  have off : ∀ x, C x → ¬ Bare G y x := by
    rintro x (a|b) e
    · exact (sa x a).2 (bare_rev e)
    · exact none ⟨x,(sb x b).2 e.1,hy,G.symm e.1,.inl (bare_rev e)⟩
  have avoid (x z : V) (a : A x) (b : B z) (yz : G.adj y z) (xz : G.adj x z) : False :=
    none ⟨z,(sb z b).2 yz,hy,G.symm yz,.inr ⟨x,(sa x a).1,xz⟩⟩
  have safe : Safe G (fun x => C x ∨ x = y) := by
    apply insertSafe (joined left right cross) off
    rintro x z (a|b) (c|d) yx yz xz
    · exact left x z a c xz
    · exact avoid x z a d yz xz
    · exact avoid z x c b yx (G.symm xz)
    · exact right x z b d xz
  exact Nat.not_lt_of_ge (cap _ safe) (Nat.lt_of_le_of_lt (Nat.le_trans size total) more)

/-- The two private neighbours can cover only 22 of 23 outsiders. -/
private theorem impossible (s : Six G I L U) (h4 : K4Free G) (cap : Cap G) : False := by
  obtain ⟨i,hi⟩ : ∃ i, I i ∧ ¬ L i := by
    apply Classical.byContradiction
    intro none
    have b : count I ≤ count L := count_mono fun i h =>
      Classical.byContradiction fun m => none ⟨i,h,m⟩
    rw [s.ic,s.lc] at b
    omega
  let R := fun y => U y ∧ ¬ Bare G i y
  have large : count U ≤ count (fiber G U i) + count R := by
    apply count_cover_le
    intro y h
    exact (Classical.em (Bare G i y)).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  have small : count R ≤ 11 * count (priv G I U i) := by
    unfold count
    apply count_covered _ (protectedBy G I U i)
    · intro y hy
      obtain ⟨p,hp,t⟩ := cover s cap hi hy.1 hy.2
      exact ⟨p,by simp [hp],t⟩
    intro p h
    exact protected_bound s h4 cap hi (by simpa using h)
  rw [s.uc,s.seven i hi] at large
  rw [s.single i hi] at small
  omega

end Six

open Reduction Exterior41 LowerPrices

/-- A pure twelve cannot have exactly six high bare neighbours.
The cap and K4-freeness suffice on the original graph. -/
theorem noPure {G : Host} (h4 : K4Free G) (cap : Cap G) (v : V)
    (d : degree G v = 12) (b : bareDegree G v = 12) (t : highBare G v = 6) : False := by
  obtain ⟨_,_,_,s⟩ := Six.equality h4 cap d b t
  exact Six.impossible s h4 cap

end Erdos151.Order67.Master
