import order67_lean.selection32.Basic

/-! A constructive size bound for a single extension. The almost-bipartition
of WitnessCore.SmallLink suffices without enumerating any seven-vertex links.
On a non-bipartite link the part containing the exceptional edge has at least
three positions. If the other part has just two, moving one endpoint gives
another split with a single exceptional edge. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open WitnessCore (TriangleFreeOn)
open scoped Classical

namespace Link
variable {G : Host} {L : Set67} {p : V → Bool} {i j : V}

def Bip (G : Host) (L : Set67) : Prop :=
  ∃ p : V → Bool, ∀ x y, L x → L y → G.adj x y → p x ≠ p y

noncomputable def size (L : Set67) (p : V → Bool) :=
  count (fun x => L x ∧ p x = true)

def flip (p : V → Bool) := fun x => !(p x)

theorem partition (L : Set67) (p : V → Bool) :
    size L p + size L (flip p) = count L := by
  apply Nat.le_antisymm
  · exact count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
      (fun _ h k => by simp [flip,h.2] at k)
  · apply count_cover_le
    intro x hx
    cases e : p x <;> simp [flip,hx,e]

theorem small_side (h : Bip G L) :
    ∃ p : V → Bool, (∀ x y, L x → L y → G.adj x y → p x ≠ p y) ∧
      size L p ≤ count L / 2 := by
  obtain ⟨p,pair⟩ := h
  have eq := partition L p
  by_cases small : size L p ≤ count L / 2
  · exact ⟨p,pair,small⟩
  refine ⟨flip p,?_,by omega⟩
  intro x y hx hy xy
  simpa [flip] using pair x y hx hy xy

/-- Orient the cut so the exceptional chord has both ends on its true side. -/
structure Defect (G : Host) (L : Set67) (p : V → Bool) (i j : V) : Prop where
  left : L i
  right : L j
  edge : G.adj i j
  pi' : p i = true
  pj' : p j = true
  unique : ∀ x y, L x → L y → G.adj x y → p x = p y →
    (x = i ∧ y = j) ∨ (x = j ∧ y = i)

theorem Defect.symm (d : Defect G L p i j) : Defect G L p j i :=
  ⟨d.right,d.left,G.symm d.edge,d.pj',d.pi',
    fun x y hx hy xy eq => (d.unique x y hx hy xy eq).symm⟩

theorem defect (tf : TriangleFreeOn G L) (seven : count L ≤ 7) (nb : ¬ Bip G L) :
    ∃ p i j, Defect G L p i j := by
  obtain ⟨p,one⟩ := WitnessCore.split_of_le_seven tf seven
  have bad : ∃ i j, L i ∧ L j ∧ G.adj i j ∧ p i = p j := by
    apply Classical.byContradiction
    intro no
    exact nb ⟨p,fun i j hi hj ij e => no ⟨i,j,hi,hj,ij,e⟩⟩
  obtain ⟨i,j,hi,hj,ij,e⟩ := bad
  cases pi' : p i
  · exact ⟨flip p,i,j,hi,hj,ij,by simp [flip,pi'],by simp [flip,← e,pi'],
      fun _ _ hx hy xy eq => one hx hy xy (by simpa [flip] using eq) hi hj ij e⟩
  · exact ⟨p,i,j,hi,hj,ij,pi',e.symm.trans pi',
      fun _ _ hx hy xy eq => one hx hy xy eq hi hj ij e⟩

def move (p : V → Bool) (i : V) := fun x => decide (x = i) || !(p x)

theorem Defect.new_edge (d : Defect G L p i j)
    {x y : V} (hx : L x) (hy : L y) (xy : G.adj x y)
    (eq : move p i x = move p i y) : (x = i ∧ p y = false) ∨ (y = i ∧ p x = false) := by
  by_cases a : x = i
  · subst x
    have b : y ≠ i := fun e => G.loopless i (e ▸ xy)
    exact .inl ⟨rfl,by simpa [move,b] using eq.symm⟩
  by_cases b : y = i
  · subst y
    exact .inr ⟨rfl,by simpa [move,a] using eq⟩
  have same : p x = p y := by simpa [move,a,b] using eq
  rcases d.unique x y hx hy xy same with t|t
  · exact (a t.1).elim
  · exact (b t.2).elim

theorem Defect.arm (d : Defect G L p i j) (nb : ¬ Bip G L) :
    ∃ x, L x ∧ p x = false ∧ G.adj i x := by
  apply Classical.byContradiction
  intro miss
  apply nb
  refine ⟨move p i,?_⟩
  intro x y hx hy xy same
  rcases d.new_edge hx hy xy same with ⟨rfl,b⟩|⟨rfl,a⟩
  · exact miss ⟨_,hy,b,xy⟩
  · exact miss ⟨_,hx,a,G.symm xy⟩

theorem Defect.two (d : Defect G L p i j) (tf : TriangleFreeOn G L) (nb : ¬ Bip G L) :
    2 ≤ size L (flip p) := by
  obtain ⟨x,hx,px,ix⟩ := d.arm nb
  obtain ⟨y,hy,py,jy⟩ := d.symm.arm nb
  apply Classical.byContradiction
  intro few
  have eq := one (A := fun t => L t ∧ flip p t = true) (x := x) (y := y)
    (show size L (flip p) ≤ 1 by omega) ⟨hx,by simp [flip,px]⟩ ⟨hy,by simp [flip,py]⟩
  subst y
  exact tf i j x d.left d.right hx ⟨d.edge,jy,G.symm ix⟩

theorem Defect.three (d : Defect G L p i j) (tf : TriangleFreeOn G L) (nb : ¬ Bip G L) :
    3 ≤ size L p := by
  apply Classical.byContradiction
  intro few
  let B := fun t => L t ∧ p t = true
  have all (x) (hx : L x) (px : p x = true) : x = i ∨ x = j := by
    by_cases a : x = i
    · exact Or.inl a
    have lt : count (fun t => B t ∧ t ≠ i) < size L p :=
      count_lt (fun _ h => h.1) (v := i) ⟨d.left,d.pi'⟩ (fun h => h.2 rfl)
    exact Or.inr (one (by omega : count (fun t => B t ∧ t ≠ i) ≤ 1)
      ⟨⟨hx,px⟩,a⟩ ⟨⟨d.right,d.pj'⟩,fun e => G.loopless i (e ▸ d.edge)⟩)
  apply nb
  refine ⟨fun t => decide (G.adj i t),?_⟩
  intro x y hx hy xy eq
  have same := decide_eq_decide.mp eq
  have bad : ¬ G.adj i x := fun e => tf i x y d.left hx hy ⟨e,xy,G.symm (same.mp e)⟩
  have side (z) (hz : L z) (e : ¬ G.adj i z) (pz : p z = true) : z = i :=
    (all z hz pz).resolve_right (fun h => e (h.symm ▸ d.edge))
  have off : ¬ G.adj i y := fun e => bad (same.mpr e)
  have a : p x ≠ true := fun h => off (side x hx bad h ▸ xy)
  have b : p y ≠ true := fun h => bad (side y hy off h ▸ G.symm xy)
  rcases d.unique x y hx hy xy (by cases h : p x <;> cases k : p y <;> first | rfl | exact (a h).elim | exact (b k).elim) with t|t
  · exact a (t.1.symm ▸ d.pi')
  · exact b (t.2.symm ▸ d.pi')

theorem Defect.rotate (d : Defect G L p i j) (tf : TriangleFreeOn G L) (nb : ¬ Bip G L)
    (few : size L (flip p) ≤ 2) :
    ∃ x, Defect G L (move p i) i x ∧ size L (move p i) ≤ 3 := by
  obtain ⟨x,hx,px,ix⟩ := d.arm nb
  obtain ⟨y,hy,py,jy⟩ := d.symm.arm nb
  let B := fun t => L t ∧ flip p t = true
  have small : count B ≤ 2 := few
  have uniq (z) (hz : L z) (pz : p z = false) (iz : G.adj i z) : z = x := by
    have diff (w) (hw : L w) (iw : G.adj i w) : w ≠ y := by
      rintro rfl
      exact tf i j w d.left d.right hw ⟨d.edge,jy,G.symm iw⟩
    have lt : count (fun t => B t ∧ t ≠ y) < count B :=
      count_lt (fun _ h => h.1) (v := y) ⟨hy,by simp [flip,py]⟩ (fun h => h.2 rfl)
    exact one (by omega : count (fun t => B t ∧ t ≠ y) ≤ 1)
      ⟨⟨hz,by simp [flip,pz]⟩,diff z hz iz⟩ ⟨⟨hx,by simp [flip,px]⟩,diff x hx ix⟩
  refine ⟨x,⟨d.left,hx,ix,by simp [move],by simp [move,px],?_⟩,?_⟩
  · intro a b ha hb ab eq
    rcases d.new_edge ha hb ab eq with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact .inl ⟨rfl,uniq _ hb h ab⟩
    · exact .inr ⟨uniq _ ha h (G.symm ab),rfl⟩
  · have bound : size L (move p i) ≤ count (fun t => t = i) + count B := by
      apply count_cover_le
      intro t ht
      by_cases a : t = i
      · exact .inl a
      · exact .inr ⟨ht.1,by simpa [move,flip,a] using ht.2⟩
    rw [count_singleton] at bound
    omega

/-- Balance both sides whenever the link is not bipartite. -/
theorem balanced (tf : TriangleFreeOn G L) (seven : count L ≤ 7) (nb : ¬ Bip G L) :
    ∃ p i j, Defect G L p i j ∧ size L p ≤ (count L + 1) / 2 ∧
      size L (flip p) ≤ (count L + 1) / 2 := by
  obtain ⟨p,i,j,d⟩ := defect tf seven nb
  have a := d.three tf nb
  have b := d.two tf nb
  have eq := partition L p
  by_cases less : size L p ≤ (count L + 1) / 2
  · exact ⟨p,i,j,d,less,by omega⟩
  obtain ⟨x,dx,h⟩ := d.rotate tf nb (by omega)
  have e := partition L (move p i)
  have f := dx.three tf nb
  exact ⟨_,_,_,dx,by omega,by omega⟩

end Link

open Link

variable {G : Host} {L : Set67}

/-- The sharp single-selection bound holds at every size through seven. -/
theorem single_extension (tf : TriangleFreeOn G L) (seven : count L ≤ 7)
    (c : V → V → Bool) (sym : ∀ x y, c x y = c y x) :
    ∃ b : V → Bool, count (fun x => L x ∧ b x = true) ≤ (count L + 1) / 2 ∧
      ∀ x y, L x → L y → G.adj x y → ¬ (b x = c x y ∧ c x y = b y) := by
  by_cases bip : Bip G L
  · obtain ⟨p,hp,small⟩ := small_side bip
    refine ⟨p,show size L p ≤ _ by omega,?_⟩
    exact fun x y hx hy xy h => hp x y hx hy xy (h.1.trans h.2)
  obtain ⟨p,i,j,d,hp,hf⟩ := balanced tf seven bip
  by_cases h : c i j = true
  · refine ⟨Link.flip p,hf,?_⟩
    rintro x y hx hy xy ⟨a,b⟩
    have same : p x = p y := by simpa [Link.flip] using a.trans b
    rcases d.unique _ _ hx hy xy same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [Link.flip,d.pi',h] at a
    · simp [Link.flip,d.pj',sym x y,h] at a
  · refine ⟨p,hp,?_⟩
    rintro x y hx hy xy ⟨a,b⟩
    rcases d.unique _ _ hx hy xy (a.trans b) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h (a.symm.trans d.pi')
    · exact h ((sym y x).trans (a.symm.trans d.pj'))

theorem seven_extension (tf : TriangleFreeOn G L) (seven : count L ≤ 7)
    (c : Triple) (sym : ∀ i x y, c i x y = c i y x) :
    ∃ u, Legal G L c u ∧ copies L u ≤ 12 := by
  have h := fun i => single_extension tf seven (c i) (sym i)
  let u : Spokes := fun i => Classical.choose (h i)
  have hu (i) := Classical.choose_spec (h i)
  have bound (i) : used L u i ≤ (count L + 1) / 2 := (hu i).1
  exact ⟨u,fun i => (hu i).2,by
    unfold copies
    have := bound 0
    have := bound 1
    have := bound 2
    omega⟩

end Erdos151.Order67.Selection32
