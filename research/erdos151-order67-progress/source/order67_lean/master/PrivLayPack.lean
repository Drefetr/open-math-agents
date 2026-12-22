import order67_lean.master.PrivLayLex
import order67_lean.master.PrivValue
import order67_lean.private41.Mask17

/-! Label the four disjoint parts of a rotated triple and minimize
within each class simultaneously. -/
namespace Erdos151.Order67.Master.Priv.Lay
open Reduction Exterior41 Private41 Private41.Rows Private41.Mask17
open scoped Classical

def join (n : Nat) (g h : Nat → V) := fun i => if i < n then g i else h (i-n)

theorem concat {S T : Set67} {n m : Nat} {g h : Nat → V}
    (f : Labels S n g) (l : Labels T m h) (dis : ∀ v, S v → ¬ T v) :
    Labels (fun v => S v ∨ T v) (n+m) (join n g h) := by
  constructor
  · intro i hi
    unfold join
    split
    · exact .inl (f.mem _ (by omega))
    · exact .inr (l.mem _ (by omega))
  · intro i j hi hj e
    unfold join at e
    split at e <;> split at e
    · exact f.inj _ _ (by omega) (by omega) e
    · exact (dis _ (f.mem _ (by omega)) (e.symm ▸ l.mem (j-n) (by omega))).elim
    · exact (dis _ (f.mem _ (by omega)) (e ▸ l.mem (i-n) (by omega))).elim
    · have := l.inj _ _ (by omega) (by omega) e
      omega

def anchor (i j k : V) (t : Nat) := if t = 1 then i else if t = 2 then j else k

structure Pack (U T : Set67) (D : V → Set67) (i j k : V) (c : Nat → Nat)
    (g : Nat → V) : Prop where
  labels : Labels (zone U T D) 17 g
  zero : ∀ r, r < 17 → c r = 0 → U (g r)
  other : ∀ r, r < 17 → c r ≠ 0 → D (anchor i j k (c r)) (g r)

variable {F : Host} {A U T : Set67} {D : V → Set67} {i j k : V} {c : Nat → Nat}
  {g : Nat → V}

theorem inside (t : Three T i j k) (a : Nat) : T (anchor i j k a) := by
  unfold anchor
  split
  · exact t.ti
  split
  · exact t.tj
  · exact t.tk

theorem assign (m : Layout F A U T D) (t : Three T i j k) {u a b d : Nat}
    (cu : count U = u) (ci : count (D i) = a) (cj : count (D j) = b)
    (ck : count (D k) = d) (sizes : u+a+b+d = 17) :
    ∃ g, Pack U T D i j k (blocks u a b) g := by
  obtain ⟨f,fl,_⟩ := labels U u cu (fun _ => 0)
  obtain ⟨p,pl,_⟩ := labels _ a ci (fun _ => 0)
  obtain ⟨q,ql,_⟩ := labels _ b cj (fun _ => 0)
  obtain ⟨r,rl,_⟩ := labels _ d ck (fun _ => 0)
  have ai := m.sub _ t.ti
  have aj := m.sub _ t.tj
  have ak := m.sub _ t.tk
  have h := concat fl pl (fun v w x => m.family.dis i v ai x w)
  have l := concat h ql (fun v w x => w.elim (m.family.dis j v aj x)
    (fun z => t.ij (m.family.unique i j v ai aj z x)))
  have all := concat l rl (fun v w x => w.elim
    (fun e => e.elim (m.family.dis k v ak x)
      (fun z => t.ik (m.family.unique i k v ai ak z x)))
    (fun z => t.jk (m.family.unique j k v aj ak z x)))
  rw [sizes] at all
  refine ⟨_,⟨⟨?_,all.inj⟩,?_,?_⟩⟩
  · intro v hv
    rcases all.mem v hv with ((w|z)|x)|y
    · exact .inl w
    · exact .inr ⟨i,t.ti,z⟩
    · exact .inr ⟨j,t.tj,x⟩
    · exact .inr ⟨k,t.tk,y⟩
  · intro v hv e
    have h : v < u := by
      unfold blocks at e
      split at e
      · assumption
      split at e
      · contradiction
      split at e <;> contradiction
    simp [join,h,show v < u+a by omega,show v < u+a+b by omega,fl.mem _ h]
  · intro v hv e
    have h : ¬ v < u := fun lt => e (by simp [blocks,lt])
    by_cases ha : v < u+a
    · simp [blocks,h,ha,anchor,join,show v < u+a+b by omega]
      exact pl.mem _ (by omega)
    by_cases hb : v < u+a+b
    · simp [blocks,h,ha,hb,anchor,join]
      exact ql.mem _ (by omega)
    simp [blocks,h,ha,hb,anchor,join]
    exact rl.mem _ (by omega)

theorem Pack.rename (w : Pack U T D i j k c g) {a b : Nat} (fit : Align c a b) :
    Pack U T D i j k c (fun r => g (swap a b r)) := by
  obtain ⟨ab,hb,e⟩ := fit
  have bs (r : Nat) (hr : r < 17) : swap a b r < 17 := by
    unfold swap; split; assumption; split <;> omega
  have cs (r : Nat) : c (swap a b r) = c r := by
    unfold swap; split
    · rename_i h; rw [h,e]
    split
    · rename_i h; rw [h,e]
    · rfl
  have inv (r : Nat) : swap a b (swap a b r) = r := by
    by_cases x : r = a
    · rw [x,swap_left,swap_right]
    by_cases y : r = b
    · rw [y,swap_right,swap_left]
    rw [fixed x y,fixed x y]
  constructor
  · refine ⟨fun _ hr => w.labels.mem _ (bs _ hr),?_⟩
    intro r s hr hs same
    have eq := w.labels.inj _ _ (bs _ hr) (bs _ hs) same
    rw [← inv r,eq,inv]
  · intro r hr eq
    exact w.zero _ (bs _ hr) ((cs r).trans eq)
  · intro r hr ne
    have out := w.other _ (bs _ hr) (by rwa [cs])
    rwa [cs] at out

noncomputable def adj (F : Host) (g : Nat → V) (a b : Nat) := decide (F.adj (g a) (g b))

structure Canonical (F : Host) (U T : Set67) (D : V → Set67) (i j k : V) (c : Nat → Nat)
    (g : Nat → V) : Prop extends Pack U T D i j k c g where
  ordered : ∀ a b, Align c a b →
    Lex (matrix (adj F g)) (matrix (move (adj F g) a b)) 289

theorem canonical (F : Host) (h : ∃ g, Pack U T D i j k c g) :
    ∃ g, Canonical F U T D i j k c g := by
  obtain ⟨g,w,lo⟩ := minimize 289 _ (fun f => matrix (adj F f)) h
  exact ⟨g,w,fun a b fit => lo _ (w.rename fit)⟩

end Erdos151.Order67.Master.Priv.Lay
