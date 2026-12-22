import Order67G11ThreeSwap

/-! Small independent replacements at a fixed vertex. -/
namespace Erdos151.Order67.G11.Three.Assignment
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67} {ends : Fin 67 → Finset (Fin 67)}
    (A : Assignment G v ends) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree v = 13)
include A h4 cap d

set_option maxHeartbeats 700000

theorem triple {D : Finset (Fin 67)} (size : D.card ≤ 2)
    {x y z : Fin 67} (hx : x ∈ coverOutsiders G v) (hy : y ∈ coverOutsiders G v)
    (hz : z ∈ coverOutsiders G v)
    (sx : ends x ⊆ D) (sy : ends y ⊆ D) (sz : ends z ⊆ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (nxy : ¬G.Adj x y) (nxz : ¬G.Adj x z) (nyz : ¬G.Adj y z) : False := by
  have nyx : ¬G.Adj y x := fun a => nxy a.symm
  have nzx : ¬G.Adj z x := fun a => nxz a.symm
  have nzy : ¬G.Adj z y := fun a => nyz a.symm
  have lim := A.swap h4 cap d {x,y,z} D
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    (by simp [sx,sy,sz]) (by simp [nxy,nxz,nyz,nyx,nzx,nzy])
  rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz] at lim
  omega

theorem quad {D : Finset (Fin 67)} (size : D.card ≤ 3)
    {x y z w : Fin 67} (hx : x ∈ coverOutsiders G v) (hy : y ∈ coverOutsiders G v)
    (hz : z ∈ coverOutsiders G v) (hw : w ∈ coverOutsiders G v)
    (sx : ends x ⊆ D) (sy : ends y ⊆ D) (sz : ends z ⊆ D) (sw : ends w ⊆ D)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (nxy : ¬G.Adj x y) (nxz : ¬G.Adj x z) (nxw : ¬G.Adj x w)
    (nyz : ¬G.Adj y z) (nyw : ¬G.Adj y w) (nzw : ¬G.Adj z w) : False := by
  have nyx : ¬G.Adj y x := fun a => nxy a.symm
  have nzx : ¬G.Adj z x := fun a => nxz a.symm
  have nzy : ¬G.Adj z y := fun a => nyz a.symm
  have nwx : ¬G.Adj w x := fun a => nxw a.symm
  have nwy : ¬G.Adj w y := fun a => nyw a.symm
  have nwz : ¬G.Adj w z := fun a => nzw a.symm
  have lim := A.swap h4 cap d {x,y,z,w} D
    (insert_subset hx (insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw))))
    (by simp [sx,sy,sz,sw]) (by simp [nxy,nxz,nxw,nyz,nyw,nzw,nyx,nzx,nzy,nwx,nwy,nwz])
  rw [card_insert_of_notMem (by simp [xy,xz,xw]),card_insert_of_notMem (by simp [yz,yw]),
    card_pair zw] at lim
  omega

#print axioms triple
#print axioms quad
end Erdos151.Order67.G11.Three.Assignment
