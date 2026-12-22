import order67_lean.exterior41.Exterior41

/-! Restoration of a prescribed leaf and the contact budget in the four-edge case. -/

namespace Erdos151.Order67.Failure

open Reduction Exterior41
open scoped Classical

variable {K : Host} {X : Set67} {x : V}

def Leaf (K : Host) (X : Set67) (x : V) : Prop :=
  X x ∧ ∃ y, X y ∧ K.adj x y ∧ ∀ z, X z → K.adj x z → z = y

/-- An outside contact with a leaf that cannot serve in any label of its row. -/
def Lost (K : Host) (X : Set67) (v x : V) : Prop :=
  ¬ X v ∧ Leaf K X x ∧ K.adj v x ∧ ∀ y, X y → K.adj x y → ¬ K.adj v y

/-- At a prescribed centre the spoke colours must be blue on the old prescription.
A proper colouring of the link suffices independently of every old edge colour. -/
theorem restore_prescribed (old : Blue (minus K x) X) (s : V → Bool)
    (proper : ∀ i j, K.adj x i → K.adj x j → K.adj i j → s i ≠ s j)
    (fixed : ∀ i, X i → K.adj x i → s i = true) : Blue K X := by
  obtain ⟨c,good,blue⟩ := old
  let f : Paint := fun i j => if i = x then s j else if j = x then s i else c i j
  have sym (i j : V) : f i j = f j i := by
    by_cases a : i = x <;> by_cases b : j = x <;> simp [f,a,b,good.1 i j]
  have star (i j) (xi : K.adj x i) (ij : K.adj i j) (jx : K.adj j x) :
      f x i ≠ f j x := by
    rw [sym j x]
    simpa only [f,if_true] using proper i j xi (K.symm jx) ij
  refine ⟨f,⟨sym,?_⟩,?_⟩
  · rintro i j k ij jk ki ⟨a,b⟩
    by_cases ix : i = x
    · subst i
      exact star j k ij jk ki (a.trans b)
    by_cases jx : j = x
    · subst j
      exact star k i jk ki ij a.symm
    by_cases kx : k = x
    · subst k
      exact star i j ki ij jk b.symm
    simp only [f,ix,jx,kx,if_false] at a b
    exact good.2 i j k ⟨ij,ix,jx⟩ ⟨jk,jx,kx⟩ ⟨ki,kx,ix⟩ ⟨a,b⟩
  · intro i j hi hj ij
    by_cases ix : i = x
    · subst i
      simpa only [f,if_true] using fixed j hj ij
    by_cases jx : j = x
    · subst j
      rw [sym]
      simpa only [f,if_true] using fixed i hi (K.symm ij)
    simpa only [f,ix,jx,if_false] using blue i j hi hj ⟨ij,ix,jx⟩

/-- Colour the neighbours of the parent red and the remaining spokes blue.
The red side is independent in the link by K₄-freeness. A blue-side edge
must then join two outside contacts that both miss the parent. -/
theorem leaf_cost (h4 : K4Free K) (bad : ¬ Blue K X)
    (min : ∀ J, Sub J K → ¬ Sub K J → Blue J X) (leaf : Leaf K X x) :
    2 ≤ count (fun v => Lost K X v x) := by
  obtain ⟨hx,y,hy,xy,uniq⟩ := leaf
  have old := min (minus K x) (cut_sub ..) (fun rev => (rev xy).2.1 rfl)
  let s := fun v => decide (¬ K.adj y v)
  have fixed (i) (hi : X i) (xi : K.adj x i) : s i = true := by
    rw [uniq i hi xi]
    exact decide_eq_true (K.loopless y)
  have lost (i j) (xi : K.adj x i) (ij : K.adj i j) (yi : ¬ K.adj y i)
      (yj : ¬ K.adj y j) : Lost K X i x := by
    refine ⟨fun hi => yj ((uniq i hi xi) ▸ ij), ⟨hx,y,hy,xy,uniq⟩, K.symm xi, ?_⟩
    intro z hz xz iz
    exact yi ((uniq z hz xz) ▸ K.symm iz)
  apply Classical.byContradiction
  intro small
  have bound : count (fun v => Lost K X v x) ≤ 1 := by omega
  apply bad
  refine restore_prescribed old s ?_ fixed
  intro i j xi xj ij eq
  have same : (¬ K.adj y i) ↔ (¬ K.adj y j) := decide_eq_decide.mp eq
  by_cases yi : K.adj y i
  · have yj : K.adj y j := Classical.byContradiction fun h => same.mpr h yi
    exact h4 x y i j xy xi xj ⟨yi,ij,K.symm yj⟩
  · have yj := same.mp yi
    have e := one bound (lost i j xi ij yi yj) (lost j i xj (K.symm ij) yj yi)
    exact K.loopless j (e ▸ ij)

end Erdos151.Order67.Failure
