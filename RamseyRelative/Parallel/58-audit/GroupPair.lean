import OuterBase
import GroupLower

namespace Price58

open Finset

namespace Graph

/-- Two adjacent sites. -/
def joined : Graph (Fin 2) where
  adj i j := i ≠ j
  symm h := Ne.symm h
  loop _ := fun h => h rfl

theorem joined_tri : joined.TriangleFree := by
  intro x y z e f g
  change x ≠ y at e
  change x ≠ z at f
  change y ≠ z at g
  omega

theorem joined_free {s : Finset (Fin 2)} (a : joined.Free s) : s.card ≤ 1 := by
  by_contra bad
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge bad)
  exact a i hi j hj ne

end Graph

namespace Grouped

variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ} {D : Design V h}
  (P : Grouped D U C)

theorem selectors_apart (p q : V → U) (hp : ∀ i ∈ D.S, p i ∈ P.cls i)
    (hq : ∀ i ∈ D.S, q i ∈ P.cls i) (hne : ∀ i ∈ D.S, p i ≠ q i) :
    Disjoint (D.S.image p) (D.S.image q) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,hi,hp'⟩ := mem_image.mp hx
  obtain ⟨j,hj,hq'⟩ := mem_image.mp hy
  have eq : i = j := by
    rw [← P.cls_tag i (p i) (hp i hi), ← P.cls_tag j (q j) (hq j hj), hp', hq']
  subst j
  exact hne i hi (hp'.trans hq'.symm)

theorem selectors_free (p : V → U) (hp : ∀ i ∈ D.S, p i ∈ P.cls i) :
    P.H.Free (D.S.image p) := by
  have ha : D.A D.S := D.origin ▸ D.star _ D.not_zero
  refine (P.a_free _ ha).mono ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨i,hi,hp i hi⟩

variable [Fintype V]

theorem trace_cap (tr : P.TraceBound) : P.H.Cap C := by
  intro t free
  by_contra bad
  rcases tr t free (by omega) with ⟨_,a⟩|⟨_,b⟩ <;> omega

theorem selector_top (tr : P.TraceBound) (p : V → U) (hp : ∀ i ∈ D.S, p i ∈ P.cls i) :
    P.H.Candidate C (D.S.image p) := by
  refine ⟨P.selectors_free p hp, ?_⟩
  intro t free miss
  by_contra bad
  rcases tr t free (by omega) with ⟨a,b⟩|⟨_,b⟩
  · obtain ⟨i,hi,home⟩ := D.hit _ a
    have hs := D.homes i hi
    have outside : p (D.home i) ∉ t :=
      disjoint_left.mp miss (mem_image.mpr ⟨_,hs,rfl⟩)
    have pos : 0 < ((P.indices t).biUnion P.cls \ t).card :=
      card_pos.mpr ⟨_,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,home,hp _ hs⟩,outside⟩⟩
    omega
  · omega

/-- Any two disjoint selections, one point of each S class per site, suffice. -/
theorem pair (tr : P.TraceBound) (ht : P.H.TriangleFree) (p q : V → U)
    (hp : ∀ i ∈ D.S, p i ∈ P.cls i) (hq : ∀ i ∈ D.S, q i ∈ P.cls i)
    (hne : ∀ i ∈ D.S, p i ≠ q i) :
    P.H.Extension C Graph.joined (fun i => if i = 0 then D.S.image p else D.S.image q) := by
  have candidates (i : Fin 2) :
      P.H.Candidate C (if i = 0 then D.S.image p else D.S.image q) := by
    split
    · exact P.selector_top tr p hp
    · exact P.selector_top tr q hq
  refine ⟨ht,Graph.joined_tri,fun i => (candidates i).1,?_,?_⟩
  · intro i j adj
    change i ≠ j at adj
    have apart := P.selectors_apart p q hp hq hne
    split <;> split
    · omega
    · exact apart
    · exact apart.symm
    · omega
  · intro s t free sites dis
    have atMost := Graph.joined_free free
    by_cases pos : 0 < s.card
    · obtain ⟨i,hi⟩ := card_pos.mp pos
      have lt := (candidates i).2 t sites (dis i hi)
      omega
    · have := P.trace_cap tr t sites
      omega

end Grouped

end Price58
