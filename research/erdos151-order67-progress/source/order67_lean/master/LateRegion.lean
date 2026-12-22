import order67_lean.histogram27.Regions
import order67_lean.histogram27.Ramsey

/-! At a vertex of internal degree at most six, the link is covered by
three positions. Delete that cover and the root. The resulting ordinary
triangle-free cap-seven region has fourteen vertices. Any two cover
positions give compatible extension rows there. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27 Weighted27.Region

variable {G : Host} {D Z S T I J : Set67} {v x y : V}

def Fifteen (G : Host) := K4Free G → ∀ D, count D = 15 → edges (barePart G D) ≤ 2 →
    SafeCap G D 7 → False

def add (D : Set67) (v : V) : Set67 := fun x => D x ∨ x = v
def diff (S T : Set67) : Set67 := fun x => S x ∧ ¬ T x

theorem split (sub : ∀ x, T x → S x) : count (diff S T) + count T = count S := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ p => p.1) sub (fun _ p => p.2)
  exact count_cover_le fun _ h => (Classical.em _).symm.imp_left fun e => ⟨h,e⟩

theorem added (e : ¬ S x) : count (add S x) = count S + 1 := by
  rw [← count_singleton x]
  apply Nat.le_antisymm
  · exact count_cover_le (fun _ h => h)
  exact count_disjoint_le (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ p eq => e (eq ▸ p))

theorem under (p : ∀ i, S i → T i) (q : Safe G T) : Safe G S :=
  ⟨fun i a j b k c => q.1 _ (p i a) _ (p j b) _ (p k c),
    fun i a j b => q.2 _ (p i a) _ (p j b)⟩

theorem extend (free : BareFree G Z) (vZ : Z v) (sub : ∀ i, T i → Z i)
    (s : Safe G T) (ind : ∀ i j, T i → T j → G.adj v i → G.adj v j → ¬ G.adj i j) :
    Safe G (add T v) := by
  have inc (i) (t : add T v i) : Z i := t.elim (sub i) (fun e => e.symm ▸ vZ)
  refine ⟨?_,fun i a j b => free _ _ (inc i a) (inc j b)⟩
  rintro i (hi|rfl) j (hj|rfl) k (hk|rfl) t
  · exact s.1 i hi j hj k hk t
  · exact ind i j hi hj t.2.2 (G.symm t.2.1) t.1
  · exact ind k i hk hi t.2.1 (G.symm t.1) t.2.2
  · exact G.loopless _ t.2.1
  · exact ind j k hj hk t.1 (G.symm t.2.2) t.2.1
  · exact G.loopless _ t.2.2
  · exact G.loopless _ t.1
  · exact G.loopless _ t.1

theorem zero (e : BareFree G Z) : edges (barePart G Z) ≤ 2 := by
  have d (i) : degree (barePart G Z) i = 0 :=
    count_empty (fun _ h => e _ _ h.1 h.2.1 h.2.2)
  have sum := sum_degree (barePart G Z)
  simp only [d,Int.natCast_zero,total_zero,twice_edges] at sum
  omega

theorem missing (h : Fifteen G) (k : K4Free G) (free : BareFree G Z)
    (c : SafeCap G Z 7) : count Z ≤ 14 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨D,inc,d⟩ := select (P := Z) (k := 15) big
  exact h k D d (zero (fun _ _ a b => free _ _ (inc _ a) (inc _ b)))
    (inheritedCap c inc)

def N (G : Host) (Z : Set67) (v : V) := fun i => Z i ∧ G.adj v i

theorem independentLink (k : K4Free G) (small : into G Z v ≤ 6) :
    ∃ I, (∀ i, I i → N G Z v i) ∧ Independent G I ∧
      count I ≤ 3 ∧ count (diff (N G Z v) I) ≤ 3 := by
  let P := N G Z v
  change count P ≤ 6 at small
  by_cases e : count P ≤ 3
  · refine ⟨fun _ => False,fun _ f => f.elim,fun _ _ f => f.elim,?_,?_⟩
    · rw [count_empty (fun _ h => h)];decide
    exact Nat.le_trans (count_mono fun _ h => h.1) e
  have tf : ∀ i j l, ¬ Tri (cut G P) i j l :=
    fun i j l t => k v i j l t.1.2.1.2 t.2.1.2.1.2 t.2.2.2.1.2
      ⟨t.1.1,t.2.1.1,t.2.2.1⟩
  have need : ramsey (count P - 3) ≤ count P := by
    have : count P = 4 ∨ count P = 5 ∨ count P = 6 := by omega
    rcases this with h|h|h <;> rw [h] <;> decide
  obtain ⟨I,sub,sz,ind⟩ := independent_of_size tf P _ (by omega) (by omega) need
  have := split sub
  exact ⟨I,sub,fun i j a b adj => ind i j a b ⟨adj,sub i a,sub j b⟩,
    by omega,by change count (diff P I) ≤ 3;omega⟩

structure Root (G : Host) (Z D I : Set67) (v : V) : Prop where
  top : Z v
  free : BareFree G Z
  cap : SafeCap G Z 8
  size : count D = 14
  sub : ∀ i, D i → Z i
  apart : ¬ D v
  cover : ∀ i, N G D v i → I i
  ind : Independent G I
  small : count I ≤ 3

def Arm (G : Host) (Z D : Set67) (v x : V) := Z x ∧ ¬ D x ∧ G.adj v x

def reaches (G : Host) (D : Set67) (v x y : V) :=
  fun i => N G D v i ∧ (G.adj x i ∨ G.adj y i)

structure Trial (G : Host) (D I S : Set67) : Prop where
  sub : ∀ i, S i → D i
  size : count S ≤ 7
  tf : NoTriangle G S
  touch : ∃ i, S i ∧ I i
  hit : ∀ T, (∀ i, T i → D i) → count T = 7 → NoTriangle G T →
    (∃ i, T i ∧ S i ∧ I i) ∨ ∃ i j, T i ∧ T j ∧ S i ∧ S j ∧ G.adj i j

structure Pair (G : Host) (D I S T : Set67) : Prop where
  left : Trial G D I S
  right : Trial G D I T
  independent : Independent G I
  few : count I ≤ 3
  eligible : ∀ i, I i → D i ∧ into G D i ≤ 6
  unit : ∀ i, S i → T i → into G D i ≤ 6 ∧ (I i → into G D i ≤ 5)

theorem Root.lower (r : Root G Z D I v) : SafeCap G D 7 := by
  intro A sub good
  have t := r.cap (add A v) (fun _ e => e.elim (fun h => r.sub _ (sub _ h))
    (fun d => d.symm ▸ r.top)) (extend r.free r.top (fun _ p => r.sub _ (sub _ p)) good
      (fun i j a b vi vj => r.ind i j (r.cover _ ⟨sub _ a,vi⟩) (r.cover _ ⟨sub _ b,vj⟩)))
  rw [added (fun a => r.apart (sub _ a))] at t
  omega

theorem Root.addArm (r : Root G Z D I v) (b : Arm G Z D v x)
    (sub : ∀ i, T i → D i) (safe : Safe G (add T x))
    (no : ∀ i, T i → G.adj x i → ¬ G.adj v i) : count (add T x) ≤ 7 := by
  have inc (i) (h : add T x i) := h.elim (fun t => r.sub _ (sub _ t))
    (fun e => e.symm ▸ b.1)
  have out : ¬ add T x v := fun h => h.elim (fun t => r.apart (sub _ t))
    (fun e => G.loopless _ (e ▸ b.2.2))
  have st : Safe G (add (add T x) v) := by
    apply extend r.free r.top inc safe
    rintro i j (a|rfl) (c|rfl) vi vj ij
    · exact r.ind _ _ (r.cover _ ⟨sub _ a,vi⟩) (r.cover _ ⟨sub _ c,vj⟩) ij
    · exact no _ a (G.symm ij) vi
    · exact no _ c ij vj
    exact G.loopless _ ij
  have upper := r.cap _ (fun i h => h.elim (inc i) (fun e => e.symm ▸ r.top)) st
  rw [added out] at upper
  omega

theorem Root.trial (r : Root G Z D I v) (h : Fifteen G) (k : K4Free G)
    (b : Arm G Z D v x) {K : Set67} (hit : ∀ i, N G D v i → G.adj x i → K i) :
    Trial G D K (N G D x) := by
  have inc (i) (e : add D x i) := e.elim (r.sub i) (fun d => d.symm ▸ b.1)
  refine ⟨fun _ t => t.1,?_,?_,?_,?_⟩
  · have e := positionCap k r.cap x
    have lt : count (N G D x) < into G Z x :=
      count_lt (fun i t => ⟨r.sub i t.1,t.2⟩) (v := v) ⟨r.top,G.symm b.2.2⟩
        (fun a => r.apart a.1)
    omega
  · exact fun _ _ _ i j l => k x _ _ _ i.2 j.2 l.2
  · apply Classical.byContradiction
    intro no
    have cap7 : SafeCap G (add D x) 7 := by
      intro B s good
      by_cases mem : B x
      · let A := erase B x
        have a (i) (e : A i) : D i := (s i e.1).resolve_right e.2
        have e : B = add A x := by
          funext i
          exact propext ⟨fun p => (Classical.em (i = x)).elim Or.inr (fun ne => .inl ⟨p,ne⟩),
            fun p => p.elim (fun t => t.1) (fun eq => eq.symm ▸ mem)⟩
        rw [e] at good ⊢
        exact r.addArm b a good (fun i t xi vi => no ⟨i,⟨a i t,xi⟩,hit i ⟨a i t,vi⟩ xi⟩)
      exact r.lower _ (fun i e => (s i e).resolve_right (fun eq => mem (eq ▸ e))) good
    have z := missing h k (fun _ _ a d => r.free _ _ (inc _ a) (inc _ d)) cap7
    rw [added b.2.1,r.size] at z
    omega
  intro T sub size tf
  apply Classical.byContradiction
  intro no
  have st : Safe G T := ⟨fun i a j d l c => tf i j l a d c,fun _ a _ d => r.free _ _ (r.sub _ (sub _ a)) (r.sub _ (sub _ d))⟩
  have sb := extend r.free b.1 (fun i e => r.sub i (sub _ e)) st (fun i j t u xi xj ij =>
    no (.inr ⟨i,j,t,u,⟨sub _ t,xi⟩,⟨sub _ u,xj⟩,ij⟩))
  have upper := r.addArm b sub sb (fun i t xi vi =>
    no (.inl ⟨i,t,⟨sub _ t,xi⟩,hit i ⟨sub _ t,vi⟩ xi⟩))
  rw [added (fun e => b.2.1 (sub _ e)),size] at upper
  omega

theorem incr {i : V} (miss : ¬ D x) (ix : G.adj i x) :
    into G D i < into G (add D x) i :=
  count_lt (fun _ p => ⟨.inl p.1,p.2⟩) (v := x) ⟨.inr rfl,ix⟩ (fun a => miss a.1)

theorem boundTwo {i : V} {w : V} (c : SafeCap G Z 8) (k : K4Free G)
    (sub : ∀ z, D z → Z z) (a : Z v) (b : Z w)
    (out : ¬ D v) (out' : ¬ D w) (ne : w ≠ v) (vi : G.adj v i) (wi : G.adj w i) :
    into G D i ≤ 6 := by
  have l := incr out (G.symm vi)
  have u := incr (D := add D v) (x := w) (fun e => e.elim out' ne) (G.symm wi)
  have t : into G (add (add D v) w) i ≤ into G Z i :=
    count_mono fun z p => ⟨p.1.elim (fun e => e.elim (sub z) (fun d => d.symm ▸ a))
      (fun d => d.symm ▸ b),p.2⟩
  have := positionCap k c i
  omega

theorem Root.pair (r : Root G Z D I v) (h : Fifteen G) (k : K4Free G)
    (a : Arm G Z D v x) (b : Arm G Z D v y) (ne : y ≠ x) :
    Pair G D (reaches G D v x y) (N G D x) (N G D y) := by
  have sub (i) (p : reaches G D v x y i) : I i := r.cover i p.1
  have vx : v ≠ x := fun d => G.loopless _ (d ▸ a.2.2)
  have vy : v ≠ y := fun d => G.loopless _ (d ▸ b.2.2)
  refine ⟨r.trial h k a (fun _ t p => ⟨t,.inl p⟩),r.trial h k b (fun _ t p => ⟨t,.inr p⟩),
    fun i j t u => r.ind i j (sub _ t) (sub _ u),Nat.le_trans (count_mono sub) r.small,?_,?_⟩
  · intro i t
    refine ⟨t.1.1,?_⟩
    rcases t.2 with p|p
    · exact boundTwo r.cap k r.sub a.1 r.top a.2.1 r.apart vx p t.1.2
    exact boundTwo r.cap k r.sub b.1 r.top b.2.1 r.apart vy p t.1.2
  intro i p q
  refine ⟨boundTwo r.cap k r.sub a.1 b.1 a.2.1 b.2.1 ne p.2 q.2,?_⟩
  intro t
  have := incr r.apart (G.symm t.1.2)
  have u := boundTwo (D := add D v) r.cap k
    (fun z e => e.elim (r.sub z) (fun d => d.symm ▸ r.top)) a.1 b.1
    (fun e => e.elim a.2.1 vx.symm) (fun e => e.elim b.2.1 vy.symm) ne p.2 q.2
  omega

def Fourteen (G : Host) := K4Free G → ∀ D, count D = 14 → BareFree G D → SafeCap G D 7 →
   ∀ I S T, Pair G D I S T → False

theorem rigidity (h : Fifteen G) (b : Fourteen G) (k : K4Free G)
    (size : count Z = 18) (free : BareFree G Z) (cap : SafeCap G Z 8) (top : Z v) :
    7 ≤ into G Z v := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨I,sub,ind,small,few⟩ := independentLink k (v := v) (Z := Z) (by omega)
  let J := diff (N G Z v) I
  let U := erase Z v
  let D := diff U J
  have jin (i) (a : J i) : U i :=
    ⟨a.1.1,fun d => G.loopless _ (d ▸ a.1.2)⟩
  have inc (i) (a : D i) := a.1.1
  have apart : ¬ D v := fun a => a.1.2 rfl
  have cover (i) (a : N G D v i) : I i :=
    Classical.byContradiction fun e => a.1.2 ⟨⟨inc i a.1,a.2⟩,e⟩
  have lower : SafeCap G D 7 := by
    intro A s good
    have t := cap (add A v) (fun _ e => e.elim (fun a => inc _ (s _ a))
      (fun d => d.symm ▸ top)) (extend free top (fun _ p => inc _ (s _ p)) good
        (fun i j a b vi vj => ind i j (cover _ ⟨s _ a,vi⟩) (cover _ ⟨s _ b,vj⟩)))
    rw [added (fun a => apart (s _ a))] at t
    omega
  have bare : BareFree G D := fun _ _ a b => free _ _ (inc _ a) (inc _ b)
  have bound := missing h k bare lower
  have n : count D + count J = count U := split jin
  have m : count U + 1 = count Z := erase_size top
  change count J ≤ 3 at few
  have card : count D = 14 := by omega
  have r : Root G Z D I v := ⟨top,free,cap,card,inc,apart,cover,ind,small⟩
  have arm (x) (a : J x) : Arm G Z D v x := ⟨a.1.1,fun d => d.2 a,a.1.2⟩
  obtain ⟨x,sx⟩ := Ramsey.member (P := J) (by omega)
  have := erase_size sx
  obtain ⟨y,sy,ne⟩ := Ramsey.member (P := erase J x) (by omega)
  exact b k D card bare lower _ _ _ (r.pair h k (arm x sx) (arm y sy) ne)

theorem regions (h : Fifteen G) (b : Fourteen G) : RegionCaps G :=
  ⟨fun k _ d free cap _ => rigidity h b k d free cap,h⟩

end Erdos151.Order67.Master.Region14
