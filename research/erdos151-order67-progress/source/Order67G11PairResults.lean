import Order67G11PairBound
import Order67G11PairSmall
import Order67G11TriangleTwelveCoverage

/-! Instantiation of the pair bound using proved predecessor rows.
The two constant-weight tests exclude edge counts at small orders. -/
namespace Erdos151.Order67.G11.Pair
open Finset SimpleGraph TriangleFloor TriangleTwelve
open scoped Classical
set_option maxRecDepth 32000

theorem bound_of_priced {s n E t : Nat} {kind : Shape} (hs : s+2 ≤ 13)
    (entry : priced ⟨s+2,n,E,kind,t⟩)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (cap : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ s+2)
    (edges : G.edgeFinset.card = E) :
    (∑ v, kind.weight (G.degree v)) ≤ t := by
  obtain ⟨b,h⟩ := entry
  exact weight_bound G ht cap edges (twelve_covered (s := s+1) (by omega))
    (twelve_covered (s := s) (by omega)) (b := b) h

theorem lift720 {E : Nat} (hf : Feasible 7 20 E) : 30 ≤ E := by
  obtain ⟨t,h,e⟩ := twelve_covered (by decide : 7 ≤ 13) hf
  change some 29 = some t at h
  have := Option.some.inj h
  by_contra! bad
  obtain ⟨G,ht,cap,edges⟩ := hf
  have price := Small.valid ⟨7,20,29,.count,19⟩ (by decide)
  have ub := bound_of_priced (s := 5) (by decide) price G ht cap
    (edges.trans (show E = 29 by omega))
  simp [Shape.weight] at ub

theorem lift829 {E : Nat} (hf : Feasible 8 29 E) : 72 ≤ E := by
  obtain ⟨t,h,e⟩ := twelve_covered (by decide : 8 ≤ 13) hf
  change some 71 = some t at h
  have := Option.some.inj h
  by_contra! bad
  obtain ⟨G,ht,cap,edges⟩ := hf
  have price := Small.valid ⟨8,29,71,.count,28⟩ (by decide)
  have ub := bound_of_priced (s := 6) (by decide) price G ht cap
    (edges.trans (show E = 71 by omega))
  simp [Shape.weight] at ub

#print axioms bound_of_priced
#print axioms lift720
#print axioms lift829
end Erdos151.Order67.G11.Pair
