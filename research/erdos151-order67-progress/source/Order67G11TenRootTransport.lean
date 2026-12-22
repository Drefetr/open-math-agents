import Order67G11TenRootEncode

/-! Apply the finite comparison after selecting a single numbering of
the physical projection. The numerical and graph witnesses use the
same supports and costs. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G11Core ZeroCover
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin 67)} {x : Fin 67}
    {D B U : Finset (Fin 67)}

theorem Projection.no_triple (V : Projection G x D B U) (R : Root G x)
    (p : Fin n ↪ Fin 67) (hz : ∀ i, p i ∈ U) : (G.comap p)ᶜ.CliqueFree 3 := by
  intro T c
  obtain ⟨i,j,k,i1,i2,i3,_⟩ := is3Clique_iff.mp c
  have ij : ¬ G.Adj (p i) (p j) := i1.2
  have ik : ¬ G.Adj (p i) (p k) := i2.2
  have jk : ¬ G.Adj (p j) (p k) := i3.2
  have hit := V.triple_support R (hz i) (hz j) (hz k)
    (p.injective.ne i1.ne) (p.injective.ne i2.ne) (p.injective.ne i3.ne)
    (fun t => ij t.1) (fun e => ij e.1) (fun e => ik e.1) (fun e => jk e.1)
  rcases hit with h | h | h
  · exact ij h.1
  · exact ik h.1
  · exact jk h.1

theorem Projection.transport (V : Projection G x D B U)
    (p : Fin n ↪ Fin 67) (onto : univ.map p = U)
    (test : Bounds (encoded G x D B p) (drawn G p)) :
    Estimates G x U (∑ y ∈ D, projected G x B y) := by
  let C := encoded G x D B p
  have number : U.card = n := by rw [← onto,card_map,card_univ,Fintype.card_fin]
  have cheaper (i : Fin n) : incidence C i ≤ a G x (p i) := by
    apply card_le_card
    intro y hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    have mem : p i ∈ J G x y := of_decide_eq_true hp
    exact mem_filter.mpr ⟨V.anchors hy,(mem_filter.mp mem).2⟩
  have budget : (∑ i, incidence C i) ≤ ∑ u ∈ U, a G x u := by
    rw [← onto,sum_map]
    exact sum_le_sum (fun i _ => cheaper i)
  have exists_pre (u) (hu : u ∈ U) : ∃ i, p i = u := by
    rw [← onto] at hu
    simpa using mem_map.mp hu
  have high (h : ∀ i, 2 ≤ incidence C i) (u) (hu : u ∈ U) : 2 ≤ a G x u := by
    obtain ⟨i,rfl⟩ := exists_pre u hu
    exact (h i).trans (cheaper i)
  constructor
  · intro six
    apply (test.six (number.symm.trans six)).trans
    refine card_le_card_of_injOn p ?_ p.injective.injOn
    intro i hi
    refine mem_filter.mpr ⟨?_,(mem_filter.mp hi).2.trans (cheaper i)⟩
    rw [← onto]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  · intro six low u hu
    obtain ⟨i,rfl⟩ := exists_pre u hu
    obtain ⟨two,three⟩ := test.six_low (number.symm.trans six) low i
    refine ⟨two.trans (cheaper i),three.trans (card_le_card_of_injOn p ?_ p.injective.injOn)⟩
    intro j hj
    refine mem_filter.mpr ⟨?_,(drawn_iff _ _ i j).mp (mem_filter.mp hj).2⟩
    rw [← onto]
    exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
  · intro seven
    obtain ⟨first,second,third⟩ := test.seven (number.symm.trans seven)
    exact ⟨first,high second,third.trans budget⟩
  · intro eight
    obtain ⟨first,second,third⟩ := test.eight (number.symm.trans eight)
    exact ⟨first,high second,third.trans budget⟩

theorem local_of_tested (tested : Tested) : LocalBound := by
  intro G x D B U R V
  by_cases lo : 6 ≤ U.card
  · let f := (Fintype.equivFinOfCardEq (α := ↥U) (Fintype.card_coe U)).symm
    let i : Fin U.card ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
    have mem (a) : i a ∈ U := (f a).property
    have four : (G.comap i).CliqueFree 4 :=
      CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨i,le_rfl⟩) R.h4
    obtain ⟨σ,c,hc,draw⟩ := ZeroAtlas.covers lo (V.small R) (G.comap i) four (V.no_triple R i mem)
    let p := σ.toEmbedding.trans i
    have onto : univ.map p = U := by
      apply eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨a,_,rfl⟩ := mem_map.mp hu
        exact mem (σ a)
      simp
    have link : drawn G p = adj U.card c := draw
    have valid := V.valid R p (fun j => mem (σ j))
    apply V.transport p onto
    rw [link] at valid ⊢
    exact tested lo (V.small R) c hc _ valid
  constructor <;> intro h <;> omega

#print axioms local_of_tested
end Erdos151.Order67.G11.PureAnchor.Ten
