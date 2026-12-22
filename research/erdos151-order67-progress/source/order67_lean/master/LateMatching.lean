import order67_lean.master.LateCores

/-! The three verified challenges exclude a common endpoint. Hence
the remaining fifteen-position problem has a matching of size two and
four ordinary thirteen-vertex projections. -/
namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27 Weighted27.Region

variable {G : Host} {Z : Set67} {x y z w : V}

def JointlyBare (G : Host) (Z : Set67) (x y : V) := Z x ∧ Z y ∧ Bare G x y

def Matching (G : Host) (Z : Set67) :=
  ∀ x y z, JointlyBare G Z x y → JointlyBare G Z x z → y = z

theorem after {v : V} (f : ¬ BareFree G (erase Z v)) :
    ∃ i j, JointlyBare G Z i j ∧ i ≠ v ∧ j ≠ v := by
  apply Classical.byContradiction
  intro no
  exact f fun i j s t b => no ⟨i,j,⟨s.1,t.1,b⟩,s.2,t.2⟩

private theorem forced (few : edges (barePart G Z) ≤ 2)
    (p : JointlyBare G Z x y) (q : JointlyBare G Z x z) (ne : y ≠ z)
    (e : JointlyBare G Z v w) (vx : v ≠ x) (wx : w ≠ x) : v = y ∨ w = y := by
  by_cases vy : v = y
  · exact .inl vy
  right
  apply Classical.byContradiction
  intro wy
  have xy : x ≠ y := fun d => G.loopless _ (d ▸ p.2.2.1)
  have a := erase_less p.2.1 p.1 (reverse p.2.2)
  have b := erase_less (Z := erase Z y) ⟨q.1,xy⟩ ⟨q.2.1,ne.symm⟩ q.2.2
  have c := erase_less (Z := erase (erase Z y) x)
    ⟨⟨e.1,vy⟩,vx⟩ ⟨⟨e.2.1,wy⟩,wx⟩ e.2.2
  unfold edges at *
  omega

theorem matching (few : edges (barePart G Z) ≤ 2)
    (nc : ∀ i, Z i → ¬ BareFree G (erase Z i)) : Matching G Z := by
  intro i j k p q
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,w,e,vi,wi⟩ := after (nc i p.1)
  have hj := forced few p q ne e vi wi
  have hk := forced few q p (Ne.symm ne) e vi wi
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
  · exact ne rfl
  · exact e.2.2.2 ⟨i,p.2.2.1,q.2.2.1⟩
  · exact e.2.2.2 ⟨i,q.2.2.1,p.2.2.1⟩
  exact ne rfl

def two (Z : Set67) (x y : V) := erase (erase Z x) y

structure Projection (G : Host) (Z : Set67) (x y : V) : Prop where
  size : count (two Z x y) = 13
  clean : BareFree G (two Z x y)
  cap : SafeCap G (two Z x y) 7

structure Double (G : Host) (Z : Set67) (x y z w : V) : Prop where
  cap : SafeCap G Z 7
  size : count Z = 15
  matchEdges : Matching G Z
  left : JointlyBare G Z x y
  right : JointlyBare G Z z w
  apart : x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w
  xz : Projection G Z x z
  xw : Projection G Z x w
  yz : Projection G Z y z
  yw : Projection G Z y w

theorem project (d : count Z = 15) (l : edges (barePart G Z) ≤ 2) (c : SafeCap G Z 7)
    (e : JointlyBare G Z x y) (f : JointlyBare G Z z w) (zx : z ≠ x) (wx : w ≠ x) :
    Projection G Z x z := by
  have g : erase Z x z := ⟨f.1,zx⟩
  have a := erase_size e.1
  have b := erase_size g
  have h := erase_less e.1 e.2.1 e.2.2
  have j := erase_less g ⟨f.2.1,wx⟩ f.2.2
  refine ⟨by unfold two;omega,free_zero ?_,inheritedCap c fun _ t => t.1.1⟩
  unfold two edges at *
  omega

theorem turn (b : JointlyBare G Z x y) : JointlyBare G Z y x := ⟨b.2.1,b.1,reverse b.2.2⟩

def DisjointCase (G : Host) := K4Free G → ∀ Z x y z w, Double G Z x y z w → False

theorem finish {G : Host} (c : Catalogue G) (u : DisjointCase G) : Fifteen G := by
  intro k Z d l h
  have nc (i) (a : Z i) := noCover c k d l h a
  have m := matching l nc
  obtain ⟨v,hv⟩ := Ramsey.member (P := Z) (by omega)
  obtain ⟨x,y,p,_,_⟩ := after (nc _ hv)
  obtain ⟨z,w,q,zx,wx⟩ := after (nc x p.1)
  have zy : z ≠ y := by
    rintro rfl
    exact wx (m _ _ _ q (turn p))
  have wy : w ≠ y := by
    rintro rfl
    exact zx (m _ _ _ (turn q) (turn p))
  exact u k Z x y z w ⟨h,d,m,p,q,⟨zx.symm,wx.symm,zy.symm,wy.symm⟩,
    project d l h p q zx wx,project d l h p (turn q) wx zx,
    project d l h (turn p) q zy wy,project d l h (turn p) (turn q) wy zy⟩

theorem caps (c : Catalogue G) (u : DisjointCase G) : RegionCaps G :=
  regionCaps (finish c u) c

end Erdos151.Order67.Master.Region14
