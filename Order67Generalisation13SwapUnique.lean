import Order67Generalisation13SwapLabels

/-! Single contacts missing the anchors have different root neighbours. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical

theorem group_unique {G : Graph} {v : Fin 67} {A : Finset (Fin 67)}
    (rt : Root G v) (ba : Basis G v A) (i : Fin 67) (hi : i∈G.neighborFinset v) :
    (groupAt G v A i).card≤1 := by
  classical
  let S := G.neighborFinset v
  let D := groupAt G v A i
  have bare (x) (hx : x∈D) := (mem_filter.mp hx).2.2 (rt.pure i hi)
  have ind : G.IsIndepSet (A∪D : Finset (Fin 67)) := by
    intro x hx z hz ne xz
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hz with k|k
    · exact ba.ind h k ne xz
    · exact missed_avoids (mem_filter.mp k).1 h xz
    · exact missed_avoids (mem_filter.mp h).1 k xz.symm
    · exact (bare x h).2 ⟨z,(bare z k).1.symm,xz.symm⟩
  have safe := Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
  have restrict {U V : Finset (Fin 67)} (s : Safe G V) (h : U⊆V) : Safe G U :=
    ⟨fun a ha b hb c hc => s.1 a (h ha) b (h hb) c (h hc),fun a ha b hb => s.2 a (h ha) b (h hb)⟩
  have add (x) (hx : x∈A∪D) : Safe G (insert x (S.erase i)) := by
    rcases mem_union.mp hx with h|h
    · exact restrict (addable_of_zero_eligible safe (ba.sub h) (ba.zero x h))
        (insert_subset_insert _ (erase_subset _ _))
    have no : ¬Safe G (insert x S) := fun hsafe =>
      hsafe.2 i (mem_insert_of_mem hi) x (mem_insert_self _ _) (bare x h)
    obtain ⟨xm,ex⟩ := mem_filter.mp h
    obtain ⟨xx,eq,_⟩ := mem_filter.mp xm
    obtain ⟨y,hy,byx,repair⟩ := single_eligible_contact_repairable_of_not_addable safe no xx rfl eq
    have yi := eligible_unique_of_card_one eq (mem_filter.mpr ⟨hi,ex⟩)
      (mem_filter.mpr ⟨hy,bare_contact_eligible (bare_symm byx)⟩)
    subst y
    exact repair
  have sub : A∪D⊆outside G v :=
    union_subset ba.sub (fun x h => (mem_filter.mp (mem_filter.mp h).1).1)
  have dis : Disjoint (S.erase i) (A∪D) := disjoint_left.mpr fun x h k =>
    (mem_filter.mp (sub k)).2.2 ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have ad : Disjoint A D := disjoint_left.mpr fun x h k => by
    have z := ba.zero x h
    have := (mem_filter.mp (mem_filter.mp k).1).2.1
    omega
  have u := rt.safe _ (independent_addable_union (restrict safe (erase_subset i S)) ind add)
  change i∈S at hi
  rw [card_union_of_disjoint dis,card_union_of_disjoint ad,card_erase_of_mem hi,ba.size] at u
  have sc : S.card=9 := (G.card_neighborFinset_eq_degree v).trans rt.deg
  change D.card≤1
  omega

#print axioms group_unique
end Erdos151.Order67.G13.Swap
