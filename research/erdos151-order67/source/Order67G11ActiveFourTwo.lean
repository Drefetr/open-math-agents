import Order67G11ActiveFour
import Order67G11LowPoint

/-! In a saturated eight-vertex non-near link a degree-two vertex
sees every degree-four vertex. -/

namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds RootedColoring G12 G11
open scoped Classical

variable {V : Type} [Fintype V] {F : SimpleGraph V}

theorem degree_two_sees (order : Fintype.card V = 8) (tri : F.CliqueFree 3)
    (diam : DiameterTwo F) (bad : ¬DegreeEight.NearBipartite F)
    {i y z : V} (yz : y ≠ z) (row : ∀ a, F.Adj i a ↔ a=y ∨ a=z) :
    4 ≤ F.degree y ∧ ∀ x, 4 ≤ F.degree x → F.Adj i x := by
  have iy := (row y).mpr (Or.inl rfl)
  have iz := (row z).mpr (Or.inr rfl)
  have nt {a b c : V} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) :=
    tri _ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have nz := nt iy iz
  have cov (v) (vy : v ≠ y) (vz : v ≠ z) : F.Adj y v ∨ F.Adj z v := by
    by_cases vi : v=i
    · exact Or.inl (vi ▸ iy.symm)
    exact (degree_two_sides tri diam i y z row).1 v vi vy vz
  let f := fun v => decide (v=y ∨ F.Adj z v)
  have blue (a b) (ab : F.Adj a b) (ha : ¬(a=y ∨ F.Adj z a))
      (hb : ¬(b=y ∨ F.Adj z b)) : False := by
    have ay := (cov a (fun h => ha (Or.inl h)) (fun h => hb (Or.inr (h ▸ ab)))).resolve_right
      (fun h => ha (Or.inr h))
    have by' := (cov b (fun h => hb (Or.inl h)) (fun h => ha (Or.inr (h ▸ ab.symm)))).resolve_right
      (fun h => hb (Or.inr h))
    exact nt ay by' ab
  have mono (a b) (ab : F.Adj a b) (same : f a = f b) :
      a=y ∧ (F.Adj y b ∧ F.Adj z b) ∨ b=y ∧ (F.Adj y a ∧ F.Adj z a) := by
    simp only [f,decide_eq_decide] at same
    have ra : a=y ∨ F.Adj z a := by
      by_contra h
      exact blue a b ab h (fun h' => h (same.mpr h'))
    have rb := same.mp ra
    rcases ra with rfl|p
    · exact Or.inl ⟨rfl,ab,rb.resolve_left ab.ne.symm⟩
    rcases rb with rfl|q
    · exact Or.inr ⟨rfl,ab.symm,p⟩
    exact (nt p q ab).elim
  obtain ⟨a,b,ab,⟨ya,za⟩,⟨yb,zb⟩⟩ :=
    two_same bad f (fun t => F.Adj y t ∧ F.Adj z t) y mono
  have inter : 2 ≤ (F.neighborFinset y ∩ F.neighborFinset z).card :=
    one_lt_card.mpr ⟨a,by simp [ya,za],b,by simp [yb,zb],ab⟩
  have union : 6 ≤ (F.neighborFinset y ∪ F.neighborFinset z).card := by
    have sub : univ \ {y,z} ⊆ F.neighborFinset y ∪ F.neighborFinset z := by
      intro v hv
      simp at hv
      simpa using cov v hv.1 hv.2
    have c := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,order] at c
    simpa [yz] using c
  have bound := card_union_add_card_inter (F.neighborFinset y) (F.neighborFinset z)
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at bound
  have mx := DegreeEight.max_degree_four order _ tri bad
  have lo : 4 ≤ F.degree y ∧ 4 ≤ F.degree z := by have := mx y; have := mx z; omega
  refine ⟨lo.1,?_⟩
  intro x hx
  by_contra non
  have xny : x ≠ y := fun e => non (e ▸ iy)
  have dis (u v : V) (xu : F.Adj x u) (uv : ¬F.Adj u v) (hu : 4 ≤ F.degree u) :
      F.Adj x v := by
    have all : F.neighborFinset x ∪ F.neighborFinset u = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,order,card_union_of_disjoint,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
      · omega
      · exact disjoint_left.mpr fun t p q => nt xu ((F.mem_neighborFinset _ _).mp p)
          ((F.mem_neighborFinset _ _).mp q)
    have h : v ∈ F.neighborFinset x ∪ F.neighborFinset u := by rw [all];simp
    simpa [uv] using h
  have both : F.Adj x y ∧ F.Adj x z := by
    rcases cov x xny (fun e => non (e ▸ iz)) with yx|zx
    · exact ⟨yx.symm,dis y z yx.symm nz lo.1⟩
    exact ⟨dis z y zx.symm (fun h => nz h.symm) lo.2,zx.symm⟩
  have sub : F.neighborFinset x ⊆ {y,z} := by
    intro v hv
    have xv := (F.mem_neighborFinset _ _).mp hv
    by_contra hn
    simp at hn
    exact (cov v hn.1 hn.2).elim (nt both.1 xv) (nt both.2 xv)
  have low := card_le_card sub
  rw [card_neighborFinset_eq_degree] at low
  simp [yz] at low
  omega

#print axioms degree_two_sees
end Erdos151.Order67.G11Core
