import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace Erdos151.RootedColoring

/-- The certified link property for a vertex with at most seven neighbors. -/
def LinkExtensionSeven : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

/-- A symmetric two-coloring with no monochromatic triangle. -/
def GoodEdgeColoring {V : Type*} (G : SimpleGraph V) (color : V → V → Bool) : Prop :=
  (∀ a b, color a b = color b a) ∧
    ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ¬ (color a b = color b c ∧ color b c = color c a)

/-- Restore the edges incident to a vertex of degree at most seven. The restored
coloring keeps the original color of every pair away from that vertex. -/
theorem exists_restore_color {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hG : G.CliqueFree 4)
    (hdeg : G.degree v ≤ 7) (hlink : LinkExtensionSeven) (color : V → V → Bool)
    (hcolor : GoodEdgeColoring (G.deleteIncidenceSet v) color) :
    ∃ c', GoodEdgeColoring G c' ∧ ∀ a b, a ≠ v → b ≠ v → c' a b = color a b := by
  let index : G.neighborSet v ≃ Fin (G.degree v) :=
    Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)
  let neighborhood := G.induce (G.neighborSet v)
  let link := neighborhood.comap index.symm
  have hneighborhood : neighborhood.CliqueFree 3 := by
    have hwhole : G.CliqueFreeOn Set.univ 4 := hG.cliqueFreeOn
    have hlocal : G.CliqueFreeOn (G.neighborSet v) 3 := by
      simpa using SimpleGraph.CliqueFreeOn.of_succ G (n := 3) hwhole (Set.mem_univ v)
    exact (G.cliqueFree_induce_iff _ _).mpr hlocal
  have htriangleFree : link.CliqueFree 3 :=
    hneighborhood.comap (SimpleGraph.Iso.comap index.symm neighborhood).toCopy.isContained
  let oldLinkColor (a b : Fin (G.degree v)) : Bool := color (index.symm a) (index.symm b)
  obtain ⟨spokes, hspokes⟩ := hlink (G.degree v) link hdeg htriangleFree oldLinkColor
    (fun a b => hcolor.1 (index.symm a) (index.symm b))
  let spokeColor (a : V) : Bool := if ha : G.Adj v a then spokes (index ⟨a, ha⟩) else false
  let restored (a b : V) : Bool :=
    if a = v then spokeColor b else if b = v then spokeColor a else color a b
  have keep (a b : V) (ha : a ≠ v) (hb : b ≠ v) : restored a b = color a b := by
    simp [restored, ha, hb]
  have rootTriangle (a b : V) (hva : G.Adj v a) (hab : G.Adj a b) (hvb : G.Adj v b) :
      ¬ (restored v a = restored a b ∧ restored a b = restored b v) := by
    have ha : a ≠ v := hva.ne.symm
    have hb : b ≠ v := hvb.ne.symm
    have habLink : link.Adj (index ⟨a, hva⟩) (index ⟨b, hvb⟩) := by
      change G.Adj (index.symm (index ⟨a, hva⟩)) (index.symm (index ⟨b, hvb⟩))
      simpa only [Equiv.symm_apply_apply] using hab
    rintro ⟨hfirst, hsecond⟩
    apply hspokes _ _ habLink
    constructor
    · simpa [restored, spokeColor, oldLinkColor, ha, hb, hva] using hfirst
    · simpa [restored, spokeColor, oldLinkColor, ha, hb, hvb] using hsecond.symm
  refine ⟨restored, ⟨?_, ?_⟩, keep⟩
  · intro a b
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [restored, ha, hb, hcolor.1 a b]
  · rintro a b c hab hbc hca ⟨hfirst, hsecond⟩
    by_cases ha : a = v
    · subst a
      exact rootTriangle b c hab hbc hca.symm ⟨hfirst, hsecond⟩
    by_cases hb : b = v
    · subst b
      exact rootTriangle c a hbc hca hab.symm ⟨hsecond, (hfirst.trans hsecond).symm⟩
    by_cases hc : c = v
    · subst c
      exact rootTriangle a b hca hab hbc.symm ⟨(hfirst.trans hsecond).symm, hfirst⟩
    apply hcolor.2 a b c
      (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩)
      (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hbc, hb, hc⟩)
      (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hca, hc, ha⟩)
    exact ⟨by simpa only [keep a b ha hb, keep b c hb hc] using hfirst,
      by simpa only [keep b c hb hc, keep c a hc ha] using hsecond⟩

end Erdos151.RootedColoring
