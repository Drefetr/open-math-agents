import Order67G11TriangleSevenBlocks

/-! Each of the eight choices meets six distinct high vertices.
The six two-element target sets are pairwise disjoint. -/
namespace Erdos151.Order67.G11.TriangleSeven
open Finset SimpleGraph
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {W A B : Finset (Fin n)} {x y : Fin n}


theorem card_sep {D : Finset (Fin n)} (a : A.card ≤ 2) (b : B.card ≤ 2)
    (c : D.card ≤ 2) (un : 6 ≤ (A ∪ B ∪ D).card) :
    A.card = 2 ∧ B.card = 2 ∧ D.card = 2 ∧ Disjoint A B ∧ Disjoint A D ∧
      Disjoint B D ∧ (A ∪ B ∪ D).card = 6 := by
  have ab := card_union_le A B
  have abd := card_union_le (A ∪ B) D
  have e : Disjoint A B := card_union_eq_card_add_card.mp (by omega)
  have f : Disjoint (A ∪ B) D := card_union_eq_card_add_card.mp (by omega)
  exact ⟨by omega,by omega,by omega,e,(disjoint_union_left.mp f).1,
    (disjoint_union_left.mp f).2,by omega⟩

structure Targets (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) where
  X : Bool → Finset (Fin n)
  Y : Bool → Finset (Fin n)
  Z : Bool → Finset (Fin n)
  xx : Disjoint (X false) (X true)
  yy : Disjoint (Y false) (Y true)
  zz : Disjoint (Z false) (Z true)
  xy : ∀ i j, Disjoint (X i) (Y j)
  xz : ∀ i k, Disjoint (X i) (Z k)
  yz : ∀ j k, Disjoint (Y j) (Z k)
  sx : ∀ i, X i ⊆ W ∧ (X i).card = 2 ∧ arcs G (X i) (X i) = 0
  sy : ∀ j, Y j ⊆ W ∧ (Y j).card = 2 ∧ arcs G (Y j) (Y j) = 0
  sz : ∀ k, Z k ⊆ W ∧ (Z k).card = 2
  bound : ∀ i j k, 2*arcs G (X i ∪ Y j ∪ Z k) W ≤
    26 + arcs G (X i ∪ Y j ∪ Z k) (X i ∪ Y j ∪ Z k)

theorem indep_insert (hy : G.IsIndepSet A) (h : ∀ u ∈ A, ¬G.Adj x u) :
    G.IsIndepSet (↑(insert x A) : Set (Fin n)) := by
  intro u hu v hv ne uv
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · exact ne rfl
  · exact h v b uv
  · exact h u a uv.symm
  · exact hy a b ne uv

theorem make_targets (R : Child G W) : Nonempty (Targets G (H G W)) := by
  obtain ⟨x,y,xp,yp,xe,ye,mix⟩ := two_pairs R
  obtain ⟨z,zs,ze⟩ := square_sides R
  let V := H G W
  let X := fun i => nb G V (x i)
  let Y := fun j => nb G V (y j)
  let Z := fun k => touch G V (z k)
  let a := fun i j k => insert (x i) (insert (y j) (z k))
  have miss {u} (hu : u ∈ P G W) {v} (hv : v ∈ C G W) : u ≠ v ∧ ¬G.Adj u v :=
    ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ hu),fun e => (mem_sdiff.mp hv).2 (mates R hu (c_sub hv) e)⟩
  have good (i j k) : a i j k ⊆ L G W ∧ (a i j k).card = 4 ∧ G.IsIndepSet (a i j k) := by
    have nv {u} (hu : u ∈ P G W) : u ∉ z k := fun h => (mem_sdiff.mp ((zs k).1 h)).2 hu
    have nz : x i ∉ insert (y j) (z k) := by
      rw [mem_insert,not_or]; exact ⟨(mix i j).1,nv (xp i)⟩
    refine ⟨insert_subset (p_sub (xp i)) (insert_subset (p_sub (yp j))
      (Subset.trans (zs k).1 c_sub)),?_,?_⟩
    · unfold a
      rw [card_insert_of_notMem nz,card_insert_of_notMem (nv (yp j)),
        (zs k).2.1]
    · apply indep_insert
      · exact indep_insert (zs k).2.2 (fun _ h => (miss (yp j) ((zs k).1 h)).2)
      · intro v hv
        rcases mem_insert.mp hv with rfl|h
        · exact (mix i j).2
        · exact (miss (xp i) ((zs k).1 h)).2
  have tg (i j k) : touch G V (a i j k) = X i ∪ Y j ∪ Z k := by
    ext v
    simp only [a,X,Y,Z,mem_touch,mem_union,mem_insert,mem_nb]
    have flip (w) : G.Adj v w ↔ G.Adj w v := ⟨fun h => h.symm,fun h => h.symm⟩
    grind
  have sep (i j k) := card_sep (A := X i) (B := Y j) (D := Z k)
    (paired R (xp i)).2.le (paired R (yp j)).2.le
    (touch_le.trans ((arcs_upper (G := G) (A := z k) (W := V) (m := 1)
      (fun _ h => (other R ((zs k).1 h)).2)).trans (by rw [(zs k).2.1])))
    (by rw [← tg]; exact touch_six R (good i j k).1 (good i j k).2.1 (good i j k).2.2)
  refine ⟨⟨X,Y,Z,adj_disj R.tri xe,adj_disj R.tri ye,?_,
    (fun i j => (sep i j false).2.2.2.1),(fun i k => (sep i false k).2.2.2.2.1),
    (fun j k => (sep false j k).2.2.2.2.2.1),
    (fun i => ⟨sub_nb,(sep i false false).1,edge_none (nb_ind R.tri)⟩),
    (fun j => ⟨sub_nb,(sep false j false).2.1,edge_none (nb_ind R.tri)⟩),
    (fun k => ⟨touch_sub,(sep false false k).2.2.1⟩),?_⟩⟩
  · apply Finset.disjoint_left.mpr
    intro v h g
    obtain ⟨_,u,hu,vu⟩ := mem_touch.mp h
    obtain ⟨_,w,hw,vw⟩ := mem_touch.mp g
    exact R.tri _ (is3Clique_triple_iff.mpr ⟨vu,vw,ze u hu w hw⟩)
  intro i j k
  have eq := (sep i j k).2.2.2.2.2.2
  rw [← tg] at eq ⊢
  have g := good i j k
  obtain ⟨t,ht,he⟩ := floor R.tri (by decide) (residual_cap R g.1 g.2.1 g.2.2)
  rw [card_sdiff_of_subset touch_sub,(counts22 R).2.2,eq] at ht
  change some 10 = some t at ht
  have := Option.some.inj ht
  have e := arcs_split (G := G) (W := H G W) (A := touch G V (a i j k)) touch_sub
  rw [high_arcs R] at e
  unfold V at *
  omega

#print axioms make_targets
end Erdos151.Order67.G11.TriangleSeven
