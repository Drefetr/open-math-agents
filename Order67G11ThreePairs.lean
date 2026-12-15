import Order67G11ThreeShort
import Order67G11ThreeSplit

/-! Each two-endpoint assignment determines an edge between private
representatives if both exist. A repeated pair would let us add two
outsiders together with one of the two private representatives. -/
namespace Erdos151.Order67.G11.Three.Repairs
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67} {ends : Fin 67 → Finset (Fin 67)}
    {A X : Finset (Fin 67)} {p : Fin 67 → Fin 67} (R : Repairs G v ends A X p)
    {i j k x y z : Fin 67}
include R

theorem sub (x) (hx : x ∈ X) : ends x ⊆ G.neighborFinset v := R.data.sub x (R.out hx)

theorem private_inj : Set.InjOn p A := by
  intro i hi j hj eq
  have one := (R.priv i hi).2
  rw [eq,(R.priv j hj).2] at one
  exact (singleton_inj.mp one).symm

omit R in
theorem not_anchor (T : Finset (Fin 67)) (sub : T ⊆ coverOutsiders G v) :
    Disjoint (G.neighborFinset v) T :=
  disjoint_left.mpr fun _ hi ho => (mem_coverOutsiders.mp (sub ho)).2 ((G.mem_neighborFinset _ _).mp hi)

theorem private_disjoint : Disjoint (G.neighborFinset v) (A.image p) := by
  apply not_anchor
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (R.priv i hi).1

theorem private_ne (hx : x ∈ X) (hi : i ∈ A) : x ≠ p i := by
  intro eq
  have := R.two x hx
  rw [eq,(R.priv i hi).2,card_singleton] at this
  omega

theorem double_disjoint : Disjoint X (A.image p) := by
  apply Finset.disjoint_left.mpr
  intro x hx hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact R.private_ne hx hi rfl

theorem private_adj (i) (hi : i ∈ A) : G.Adj (p i) i :=
  R.data.adj _ (R.priv i hi).1 _ (by rw [(R.priv i hi).2];simp)

theorem double_apart (hx : x ∈ X) (hy : y ∈ X) (ix : i ∈ ends x) (iy : i ∈ ends y) :
    ¬G.Adj x y := R.data.apart _ (R.out hx) _ (R.out hy) ⟨i,mem_inter.mpr ⟨ix,iy⟩⟩

theorem private_apart (hx : x ∈ X) (hi : i ∈ A) (ix : i ∈ ends x) : ¬G.Adj x (p i) :=
  R.data.apart _ (R.out hx) _ (R.priv i hi).1 ⟨i,mem_inter.mpr ⟨ix,by simp [(R.priv i hi).2]⟩⟩

theorem hit (hx : x ∈ X) : (ends x ∩ A).Nonempty := by
  by_contra miss
  have dis : Disjoint (ends x) A := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp miss)
  have size := card_le_card (union_subset (R.sub x hx) R.inside)
  rw [card_union_of_disjoint dis,R.two x hx,card_neighborFinset_eq_degree,R.degree] at size
  have := R.large
  omega

theorem unique : Set.InjOn ends X := by
  intro x hx y hy eq
  by_contra ne
  obtain ⟨i,h⟩ := R.hit hx
  obtain ⟨ix,hi⟩ := mem_inter.mp h
  have iy : i ∈ ends y := eq ▸ ix
  exact R.data.triple R.four R.cap R.degree (R.two x hx).le
    (R.out hx) (R.out hy) (R.priv i hi).1 Subset.rfl (subset_of_eq eq.symm)
    (by rw [(R.priv i hi).2];exact singleton_subset_iff.mpr ix)
    ne (R.private_ne hx hi) (R.private_ne hy hi)
    (R.double_apart hx hy ix iy) (R.private_apart hx hi ix) (R.private_apart hy hi iy)

theorem private_edge (hx : x ∈ X) (ix : i ∈ ends x) (jx : j ∈ ends x)
    (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j) : G.Adj (p i) (p j) := by
  by_contra no
  exact R.data.triple R.four R.cap R.degree (R.two x hx).le
    (R.out hx) (R.priv i hi).1 (R.priv j hj).1 Subset.rfl
    (by rw [(R.priv i hi).2];exact singleton_subset_iff.mpr ix)
    (by rw [(R.priv j hj).2];exact singleton_subset_iff.mpr jx)
    (R.private_ne hx hi) (R.private_ne hx hj) (fun e => ne (R.private_inj hi hj e))
    (R.private_apart hx hi ix) (R.private_apart hx hj jx) no

#print axioms unique
#print axioms private_edge
end Erdos151.Order67.G11.Three.Repairs
