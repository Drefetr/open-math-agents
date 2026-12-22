import Order67G11LowerLinks

/-!
The cap at a root constrains *every subset* of the independent outsiders.
At a heavy root with two marks, the common neighbours of the marked pair
are independent. Their bare contacts in the link have deficiency at most
one, with the same free unit shared by the entire family.
-/
namespace Erdos151.Order67.G11.LowerLinks

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

private theorem flip {u v : Fin n} (b : Bare G u v) : Bare G v u :=
  ⟨b.1.symm,fun ⟨w,wv,wu⟩ => b.2 ⟨w,wu,wv⟩⟩

theorem independent_exchange (cap : Cap G) (A W : Finset (Fin n)) (dis : Disjoint A W)
    (iA : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b)
    (iW : ∀ a ∈ W, ∀ b ∈ W, ¬G.Adj a b)
    (avoid : ∀ x ∈ W, ∀ a ∈ A, ¬Bare G x a) :
    A.card + W.card ≤ 13 := by
  rw [← card_union_of_disjoint dis]
  apply cap
  simp only [mem_union]
  constructor
  · intro a ha b hb c hc t
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact iA a ha b hb t.1
    · exact hc.elim (fun h => iA a ha c h t.2.1) (fun h => iW b hb c h t.2.2)
    · exact hc.elim (fun h => iA b hb c h t.2.2) (fun h => iW a ha c h t.2.1)
    · exact iW a ha b hb t.1
  · intro a ha b hb e
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact iA a ha b hb e.1
    · exact avoid b hb a ha (flip G e)
    · exact avoid a ha b hb e
    · exact iW a ha b hb e.1

/-- A set D deleting all internal edges of the link and all bare contacts
from independent outsiders W pays for those outsiders, up to 13 minus d(v). -/
theorem link_exchange (cap : Cap G) (v : Fin n) (D W : Finset (Fin n))
    (out : ∀ x ∈ W, ¬G.Adj v x)
    (ind : ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y)
    (cover : ∀ a b, G.Adj v a → G.Adj v b → G.Adj a b → a ∈ D ∨ b ∈ D)
    (paid : ∀ x ∈ W, ∀ a, G.Adj v a → Bare G x a → a ∈ D) :
    G.degree v + W.card ≤ 13 + D.card := by
  let N := G.neighborFinset v
  have h : (N \ D).card + W.card ≤ 13 := by
    apply independent_exchange G cap _ _ _ _ ind
    · intro x hx a ha b
      obtain ⟨va,avoid⟩ := mem_sdiff.mp ha
      exact avoid (paid x hx a ((G.mem_neighborFinset _ _).mp va) b)
    · exact disjoint_left.mpr fun x hx hw =>
        out x hw ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1)
    · intro a ha b hb ab
      obtain ⟨va,avoidA⟩ := mem_sdiff.mp ha
      obtain ⟨vb,avoidB⟩ := mem_sdiff.mp hb
      exact (cover a b ((G.mem_neighborFinset _ _).mp va)
        ((G.mem_neighborFinset _ _).mp vb) ab).elim avoidA avoidB
  have hx : N.card ≤ (N \ D).card + D.card := card_le_card_sdiff_add_card
  have eq : N.card = G.degree v := G.card_neighborFinset_eq_degree _
  omega

/-- If the marked neighbours are p and q, every family W of other common
neighbours of p,q needs at least |W|−1 distinct bare contacts into N(v).
Here D can be *any* set containing those contacts. -/
theorem pair_exchange (h4 : G.CliqueFree 4) (cap : Cap G) {v p q : Fin n}
    (degree : G.degree v = 13) (pair : marks G v = {p,q}) (pq : G.Adj p q)
    (W D : Finset (Fin n)) (common : ∀ x ∈ W, G.Adj x p ∧ G.Adj x q)
    (paid : ∀ x ∈ W, ∀ a, Bare G v a → Bare G x a → a ∈ D) :
    W.card ≤ D.card + 1 := by
  have vp : G.Adj v p :=
    (mem_filter.mp (show p ∈ marks G v by simp [pair])).2.1
  have vq : G.Adj v q :=
    (mem_filter.mp (show q ∈ marks G v by simp [pair])).2.1
  have out (x) (hx : x ∈ W) (vx : G.Adj v x) : False :=
    no_four G h4 vx vp vq (common x hx).1 (common x hx).2 pq
  have ind (x) (hx : x ∈ W) (y) (hy : y ∈ W) (xy : G.Adj x y) : False :=
    no_four G h4 xy (common x hx).1 (common x hx).2
      (common y hy).1 (common y hy).2 pq
  have cover (a b) (va : G.Adj v a) (vb : G.Adj v b) (ab : G.Adj a b) :
      a ∈ insert p D ∨ b ∈ insert p D := by
    have ha := in_marks G va vb ab
    have hb := in_marks G vb va ab.symm
    simp only [pair,mem_insert,mem_singleton] at ha hb
    rcases ha with h | h
    · exact .inl (mem_insert.mpr (.inl h))
    rcases hb with g | g
    · exact .inr (mem_insert.mpr (.inl g))
    exact False.elim (ab.ne (h.trans g.symm))
  have paid' (x) (hx : x ∈ W) (a) (va : G.Adj v a) (xa : Bare G x a) :
      a ∈ insert p D := by
    by_cases b : Bare G v a
    · exact mem_insert_of_mem (paid x hx a b xa)
    have ha : a ∈ marks G v := mem_filter.mpr ⟨mem_univ _,va,b⟩
    simp only [pair,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_insert_self _ _
    exact False.elim (xa.2 ⟨p,(common x hx).1.symm,pq⟩)
  have b := link_exchange G cap v (insert p D) W out ind cover paid'
  have := card_insert_le p D
  omega

/-- An outsider with no bare contact to a degree-thirteen root's link
must see both ends of some link edge. -/
theorem zero_sees_edge (h4 : G.CliqueFree 4) (cap : Cap G) {v x : Fin n}
    (degree : G.degree v = 13) (out : ¬ G.Adj v x)
    (zero : ∀ a, G.Adj v a → ¬Bare G x a) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  by_contra miss
  let N := G.neighborFinset v
  have h : (insert x N).card ≤ 13 := by
    apply cap
    simp only [N,mem_insert,mem_neighborFinset]
    constructor
    · intro a ha b hb c hc t
      rcases ha with rfl | va
      · have vb := hb.resolve_left t.1.ne.symm
        have vc := hc.resolve_left t.2.1.ne.symm
        exact miss ⟨_,_,vb,vc,t.2.2,t.1,t.2.1⟩
      rcases hb with rfl | vb
      · have vc := hc.resolve_left t.2.2.ne.symm
        exact miss ⟨_,_,va,vc,t.2.1,t.1.symm,t.2.2⟩
      rcases hc with rfl | vc
      · exact miss ⟨_,_,va,vb,t.1,t.2.1.symm,t.2.2.symm⟩
      exact no_four G h4 va vb vc t.1 t.2.1 t.2.2
    · intro a ha b hb e
      rcases ha with rfl | va
      · exact zero _ (hb.resolve_left e.1.ne.symm) e
      rcases hb with rfl | vb
      · exact zero _ va (flip G e)
      exact e.2 ⟨v,va,vb⟩
  rw [card_insert_of_notMem (show x ∉ N from fun hx =>
    out ((G.mem_neighborFinset _ _).mp hx)), G.card_neighborFinset_eq_degree, degree] at h
  omega

/-- Uniform form for arbitrary sets W of zero-contact outsiders. A pure
thirteen has none, a mixed heavy thirteen has at most one. -/
theorem heavy_zero_bound (h4 : G.CliqueFree 4) (cap : Cap G) {v : Fin n}
    (degree : G.degree v = 13) (heavy : 11 ≤ bareDegree G v)
    (W : Finset (Fin n)) (out : ∀ x ∈ W, ¬G.Adj v x)
    (zero : ∀ x ∈ W, ∀ a, G.Adj v a → ¬Bare G x a) :
    2 * W.card ≤ G.degree v - bareDegree G v := by
  have seen (x) (hx : x ∈ W) := zero_sees_edge G h4 cap degree (out x hx) (zero x hx)
  rcases heavy_link G h4 cap v heavy with empty | ⟨_,b,_,p,q,pair,pq,uniq⟩
  · have w : W = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨a,y,va,vy,ay,_,_⟩ := seen x hx
      have bad := in_marks G va vy ay
      simp [empty] at bad
    simp [w]
  have common (x) (hx : x ∈ W) : G.Adj x p ∧ G.Adj x q := by
    obtain ⟨a,y,va,vy,ay,xa,xy⟩ := seen x hx
    rcases uniq a y va vy ay with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨xa,xy⟩
    · exact ⟨xy,xa⟩
  have h := pair_exchange G h4 cap degree pair pq W ∅ common
    (fun x hx a va xa => False.elim (zero x hx a va.1 xa))
  rw [card_empty] at h
  omega

#print axioms independent_exchange
#print axioms link_exchange
#print axioms pair_exchange
#print axioms zero_sees_edge
#print axioms heavy_zero_bound

end Erdos151.Order67.G11.LowerLinks
