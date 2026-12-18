import Order67BareEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
Structural facts for the lower frontier. These results use only the ambient
definition of bare edges and the graph library. The two abbreviations expand
to the safe-set cap of Order67Reduction and the marked neighbour set of
Order67Generalisation12ContactIncidence, respectively.
-/
namespace Erdos151.Order67.G11.LowerLinks

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

abbrev Cap : Prop :=
  ∀ S : Finset (Fin n),
    ((∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b) → S.card ≤ 13

noncomputable abbrev marks (v : Fin n) : Finset (Fin n) :=
  univ.filter fun z => G.Adj v z ∧ ¬ Bare G v z

theorem no_four {a b c d : Fin n} (h4 : G.CliqueFree 4)
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  have t := is3Clique_triple_iff.mpr ⟨bc,bd,cd⟩
  refine h4 _ (t.insert (a := a) ?_)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ab
  · exact ac
  · exact ad

theorem degree_cap (h4 : G.CliqueFree 4) (cap : Cap G) (v : Fin n) :
    G.degree v ≤ 13 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply cap
  simp only [mem_neighborFinset]
  exact ⟨fun a va b vb c vc t => no_four G h4 va vb vc t.1 t.2.1 t.2.2,
    fun a va b vb h => h.2 ⟨v, va, vb⟩⟩

private theorem partition (v : Fin n) :
    G.degree v = bareDegree G v + (marks G v).card := by
  let N := G.neighborFinset v
  have b : N.filter (Bare G v) = univ.filter (Bare G v) := by
    ext x
    simp only [N, mem_filter, mem_neighborFinset, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.1
  have m : N.filter (fun x => ¬ Bare G v x) = marks G v := by
    ext x
    simp [N, marks]
  have h := card_filter_add_card_filter_not (s := N) (Bare G v)
  rw [b,m] at h
  rw [← G.card_neighborFinset_eq_degree]
  exact h.symm

theorem marked_mate {v x : Fin n} (hx : x ∈ marks G v) :
    ∃ y ∈ marks G v, G.Adj x y := by
  obtain ⟨vx,nb⟩ := (mem_filter.mp hx).2
  obtain ⟨z,zv,zx⟩ := Classical.byContradiction fun hn => nb ⟨vx,hn⟩
  exact ⟨z,mem_filter.mpr
    ⟨mem_univ _,zv.symm,fun bad => bad.2 ⟨x,vx.symm,zx.symm⟩⟩,zx.symm⟩

theorem marked_ne_one (v : Fin n) : (marks G v).card ≠ 1 := by
  intro h
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  obtain ⟨y,hy,xy⟩ := marked_mate G (v := v) (x := x) (by simp [hx])
  rw [hx] at hy
  exact xy.ne (mem_singleton.mp hy).symm

theorem heavy_types (h4 : G.CliqueFree 4) (cap : Cap G) (v : Fin n) :
    11 ≤ bareDegree G v ↔
      G.degree v = 11 ∧ bareDegree G v = 11 ∨
      G.degree v = 12 ∧ bareDegree G v = 12 ∨
      G.degree v = 13 ∧ bareDegree G v = 13 ∨
      G.degree v = 13 ∧ bareDegree G v = 11 := by
  have := degree_cap G h4 cap v
  have := partition G v
  have := marked_ne_one G v
  omega

theorem exceptional_types (h4 : G.CliqueFree 4) (cap : Cap G) (v : Fin n) :
    22 ≤ G.degree v + bareDegree G v ↔
      G.degree v = 11 ∧ bareDegree G v = 11 ∨
      G.degree v = 12 ∧ bareDegree G v = 10 ∨
      G.degree v = 12 ∧ bareDegree G v = 12 ∨
      G.degree v = 13 ∧ bareDegree G v = 9 ∨
      G.degree v = 13 ∧ bareDegree G v = 10 ∨
      G.degree v = 13 ∧ bareDegree G v = 11 ∨
      G.degree v = 13 ∧ bareDegree G v = 13 := by
  have := degree_cap G h4 cap v
  have := partition G v
  have := marked_ne_one G v
  omega

theorem in_marks {v x y : Fin n}
    (vx : G.Adj v x) (vy : G.Adj v y) (xy : G.Adj x y) :
    x ∈ marks G v := mem_filter.mpr
      ⟨mem_univ _,vx,fun b => b.2 ⟨y,vy.symm,xy.symm⟩⟩

/-- At a mixed heavy root the two marked neighbours span the only edge in its link. -/
theorem heavy_link (h4 : G.CliqueFree 4) (cap : Cap G) (v : Fin n)
    (heavy : 11 ≤ bareDegree G v) :
    marks G v = ∅ ∨
    (G.degree v = 13 ∧ bareDegree G v = 11 ∧ (marks G v).card = 2 ∧
      ∃ p q, marks G v = {p,q} ∧ G.Adj p q ∧
        ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y →
          (x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
  by_cases z : (marks G v).card = 0
  · exact Or.inl (card_eq_zero.mp z)
  have := degree_cap G h4 cap v
  have := partition G v
  have := marked_ne_one G v
  have two : (marks G v).card = 2 := by omega
  obtain ⟨p,q,_,pair⟩ := card_eq_two.mp two
  have pq : G.Adj p q := by
    obtain ⟨y,hy,py⟩ := marked_mate G (v := v) (x := p) (by simp [pair])
    simp only [pair,mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact False.elim (py.ne rfl)
    · exact py
  refine Or.inr ⟨by omega,by omega,two,p,q,pair,pq,?_⟩
  intro x y vx vy xy
  have hx := in_marks G vx vy xy
  have hy := in_marks G vy vx xy.symm
  simp only [pair,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (xy.ne rfl)
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact False.elim (xy.ne rfl)

#print axioms heavy_types
#print axioms exceptional_types
#print axioms heavy_link
end Erdos151.Order67.G11.LowerLinks
