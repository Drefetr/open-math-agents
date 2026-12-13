import Order67Generalisation12WeightedRootLuna

/-! Only marked neighbours can be endpoints of edges internal to the deleted tail. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph
open scoped Classical

theorem deleted_tail_bound {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj] (v : V) {h : Nat}
    (e : Fin h ↪ V) (row : ∀ z, (markedGraph L).Adj v z ↔ ∃ i, e i=z)
    (F : SimpleGraph (Fin h)) (sub : L.graph.comap e≤F) (A : Finset (Fin h)) :
    let T := L.graph.neighborFinset v \ A.map e
    let B := univ \ A
    (L.graph.induce (T : Set V)).edgeFinset.card ≤ (F.induce (B : Set (Fin h))).edgeFinset.card := by
  classical
  intro T B
  let f : T ↪ V := Function.Embedding.subtype _
  let g : B ↪ V := (Function.Embedding.subtype (fun x => x∈B)).trans e
  have pre (x y : T) (xy : L.graph.Adj x.val y.val) : ∃ i : B, g i=f x := by
    obtain ⟨xv,nx⟩ := mem_sdiff.mp x.property
    have vx := (L.graph.mem_neighborFinset _ _).mp xv
    have vy := (L.graph.mem_neighborFinset _ _).mp (mem_sdiff.mp y.property).1
    have mark : (markedGraph L).Adj v x.val :=
      ⟨vx,fun bad => L.forbidden_no_triangle bad y.val ⟨vy.symm,xy.symm⟩⟩
    obtain ⟨i,hi⟩ := (row _).mp mark
    exact ⟨⟨i,mem_sdiff.mpr ⟨mem_univ _,fun ai => nx (mem_map.mpr ⟨i,ai,hi⟩)⟩⟩,hi⟩
  have incl : (L.graph.induce (T : Set V)).edgeFinset.map f.sym2Map ⊆
      (F.induce (B : Set (Fin h))).edgeFinset.map g.sym2Map := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    induction a using Sym2.inductionOn with
    | _ x y =>
      have xy : L.graph.Adj (f x) (f y) := mem_edgeFinset.mp ha
      obtain ⟨i,hi⟩ := pre x y xy
      obtain ⟨j,hj⟩ := pre y x xy.symm
      refine mem_map.mpr ⟨s(i,j),mem_edgeFinset.mpr ?_,?_⟩
      · apply sub
        change L.graph.Adj (g i) (g j)
        rw [hi,hj]
        exact xy
      · change s(g i,g j)=s(f x,f y)
        rw [hi,hj]
  simpa only [card_map] using card_le_card incl

#print axioms deleted_tail_bound
end Erdos151.Order67.Generalisation12.Luna
