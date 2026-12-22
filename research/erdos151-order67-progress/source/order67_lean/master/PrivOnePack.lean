import order67_lean.master.PrivOneCheck
import order67_lean.master.PrivLayModel
import order67_lean.private41.OneQuad

/-! The first fourteen positions are a seven-set W, the four at x,
and one of the separated triples at y. -/
namespace Erdos151.Order67.Master.Priv.One
open Reduction Exterior41 Private41 Lay
open scoped Classical

structure Base (M : Host) (A W : Set67) (D : V → Set67) (x y : V) : Prop where
  cand : Candidate M A W D
  ten : count A = 10
  seven : count W = 7
  ax : A x
  ay : A y
  quad : count (D x) = 4
  trio : count (D y) = 3
  separated : ∀ v, W v ∨ D x v → into M (D y) v ≤ 1

def part (x y : V) (i : Nat) := if i = 1 then x else y

structure Tagged (W : Set67) (D : V → Set67) (x y : V) (g : Nat → V) : Prop where
  labels : Labels (fun v => (W v ∨ D x v) ∨ D y v) 14 g
  zero : ∀ r, r < 14 → parts r = 0 → W (g r)
  other : ∀ r, r < 14 → parts r ≠ 0 → D (part x y (parts r)) (g r)

variable {M : Host} {A W : Set67} {D : V → Set67} {x y : V} {g : Nat → V}

theorem Base.assign (h : Base M A W D x y) : ∃ g, Tagged W D x y g := by
  obtain ⟨f,fl,_⟩ := labels _ _ h.seven (fun _ => 0)
  obtain ⟨p,pl,_⟩ := labels _ _ h.quad (fun _ => 0)
  obtain ⟨q,ql,_⟩ := labels _ _ h.trio (fun _ => 0)
  have ne : x ≠ y := by
    intro e
    have z := h.quad
    rw [e,h.trio] at z
    contradiction
  have l := concat fl pl (fun v w d => h.cand.dis x v h.ax d w)
  have all := concat l ql (fun v w d => w.elim (h.cand.dis y v h.ay d)
    (fun z => ne (h.cand.unique x y v h.ax h.ay z d)))
  refine ⟨_,all,?_,?_⟩
  · intro r hr e
    have lt : r < 7 := by
      unfold parts blocks at e
      split at e
      · assumption
      split at e
      · contradiction
      contradiction
    simp [join,lt,show r < 11 by omega,fl.mem _ lt]
  · intro r hr e
    have hi : ¬r < 7 := fun lt => e (by simp [parts,blocks,lt])
    by_cases lt : r < 11
    · simp [parts,blocks,hi,lt,part,join]
      exact pl.mem _ (by omega)
    simp [parts,blocks,hi,lt,hr,part,join]
    exact ql.mem _ (by omega)

theorem Tagged.rename (w : Tagged W D x y g) {a b : Nat} (fit : One.Align parts a b) :
    Tagged W D x y (fun r => g (swap a b r)) := by
  obtain ⟨ab,hb,e⟩ := fit
  have bs (r : Nat) (hr : r < 14) : swap a b r < 14 := by
    unfold Lay.swap; split; assumption; split <;> omega
  have cs (r : Nat) : parts (swap a b r) = parts r := by
    unfold Lay.swap; split
    · rename_i h; rw [h,e]
    split
    · rename_i h; rw [h,e]
    · rfl
  have inv (r : Nat) : swap a b (swap a b r) = r := by
    by_cases h : r = a
    · rw [h,swap_left,swap_right]
    by_cases j : r = b
    · rw [j,swap_right,swap_left]
    rw [fixed h j,fixed h j]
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

structure Ordered (M : Host) (W : Set67) (D : V → Set67) (x y : V) (g : Nat → V) : Prop
    extends Tagged W D x y g where
  ordered : ∀ a b, One.Align parts a b →
    Lex (matrix (adj M g)) (matrix (move (adj M g) a b)) 289

theorem Base.canonical (h : Base M A W D x y) : ∃ g, Ordered M W D x y g := by
  obtain ⟨g,w,lo⟩ := minimize 289 _ (fun f => matrix (adj M f)) h.assign
  exact ⟨g,w,fun a b fit => lo _ (w.rename fit)⟩

theorem Base.anchor (h : Base M A W D x y) (i : Nat) : A (part x y i) := by
  unfold part; split; exact h.ax; exact h.ay

end Erdos151.Order67.Master.Priv.One
