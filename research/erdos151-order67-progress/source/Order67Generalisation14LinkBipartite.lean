import Order67Generalisation14LinkMisses

/-! A large triangle-free link where every edge misses a clique must be bipartite. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph
open scoped Classical

theorem link_bipartite_of_misses {n : Nat} (G : SimpleGraph (Fin n)) (N : Finset (Fin n))
    (size : 9≤N.card)
    (tf : ∀ x∈N, ∀ y∈N, ∀ z∈N, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (miss : ∀ x∈N, ∀ y∈N, G.Adj x y → ∀ u∈N, ∀ v∈N, u≠v →
      ¬G.Adj x u → ¬G.Adj y u → ¬G.Adj x v → ¬G.Adj y v → G.Adj u v) :
    ∃ f : Fin n → Bool, ∀ x∈N, ∀ y∈N, G.Adj x y → f x≠f y := by
  classical
  by_cases edge : ∃ x∈N, ∃ y∈N, G.Adj x y
  case neg => exact ⟨fun _ => false,fun x hx y hy h => False.elim (edge ⟨x,hx,y,hy,h⟩)⟩
  obtain ⟨x,hx,y,hy,xy⟩ := edge
  let R (z : Fin n) := N.filter (G.Adj z)
  have large : ∃ z∈N, 4≤(R z).card := by
    by_contra! low
    let U := R x ∪ R y
    let D := N \ U
    have small : U.card≤6 := (card_union_le _ _).trans (by have := low x hx; have := low y hy; omega)
    have sub : U⊆N := union_subset (filter_subset _ _) (filter_subset _ _)
    have hd : 3≤D.card := by dsimp [D]; rw [card_sdiff_of_subset sub]; omega
    have out (a : Fin n) (ha : a∈D) : a∈N ∧ ¬G.Adj x a ∧ ¬G.Adj y a := by
      obtain ⟨hn,hm⟩ := mem_sdiff.mp ha
      exact ⟨hn,fun h => hm (mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)),
        fun h => hm (mem_union_right _ (mem_filter.mpr ⟨hn,h⟩))⟩
    have cl (a : Fin n) (ha : a∈D) (b : Fin n) (hb : b∈D) (ne : a≠b) : G.Adj a b :=
      miss x hx y hy xy a (out a ha).1 b (out b hb).1 ne (out a ha).2.1 (out a ha).2.2
        (out b hb).2.1 (out b hb).2.2
    obtain ⟨T,ts,t3⟩ := exists_subset_card_eq hd
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp t3
    have ha := ts (show a∈({a,b,c} : Finset _) by simp)
    have hb := ts (show b∈({a,b,c} : Finset _) by simp)
    have hc := ts (show c∈({a,b,c} : Finset _) by simp)
    exact tf a (out a ha).1 b (out b hb).1 c (out c hc).1 (cl a ha b hb ab) (cl a ha c hc ac) (cl b hb c hc bc)
  obtain ⟨r,hr,high⟩ := large
  let A := R r
  have inside : A⊆N := filter_subset _ _
  have independent (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈A) : ¬G.Adj a b :=
    tf r hr a (inside ha) b (inside hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  let C (a : Fin n) := A.filter (G.Adj a)
  have many (a : Fin n) (ha : a∈N) (pos : 0<(C a).card) : A.card≤(C a).card+1 := by
    obtain ⟨b,hb⟩ := card_pos.mp pos
    obtain ⟨ba,ab⟩ := mem_filter.mp hb
    have one : (A \ C a).card≤1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨ua,nu⟩ := mem_sdiff.mp hu
      obtain ⟨va,nv⟩ := mem_sdiff.mp hv
      by_contra ne
      exact independent u ua v va (miss a ha b (inside ba) ab u (inside ua) v (inside va) ne
        (fun h => nu (mem_filter.mpr ⟨ua,h⟩)) (independent b ba u ua)
        (fun h => nv (mem_filter.mpr ⟨va,h⟩)) (independent b ba v va))
    have sum := card_sdiff_add_card_eq_card (show C a⊆A from filter_subset _ _)
    omega
  refine ⟨fun a => decide (0<(C a).card),?_⟩
  intro a ha b hb ab eq
  change 4≤A.card at high
  by_cases pos : 0<(C a).card
  · have posb : 0<(C b).card := by simpa [pos] using eq.symm
    have dis : Disjoint (C a) (C b) := by
      apply Finset.disjoint_left.mpr
      intro z za zb
      exact tf a ha b hb z (inside (mem_filter.mp za).1) ab (mem_filter.mp za).2 (mem_filter.mp zb).2
    have count := card_le_card (show C a ∪ C b ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at count
    have := many a ha pos
    have := many b hb posb
    omega
  · have negb : ¬0<(C b).card := by simpa [pos] using eq.symm
    have one : A.card≤1 := by
      apply card_le_one.mpr
      intro u hu v hv
      by_contra ne
      exact independent u hu v hv (miss a ha b hb ab u (inside hu) v (inside hv) ne
        (fun h => pos (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩⟩))
        (fun h => negb (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩⟩))
        (fun h => pos (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩))
        (fun h => negb (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩)))
    omega

#print axioms link_bipartite_of_misses
end Erdos151.Order67.G11Core
