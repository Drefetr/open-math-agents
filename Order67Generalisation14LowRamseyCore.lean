import Order67Generalisation14OriginalColourExclusion
import RootedSpokeExtension

/-! A physical noncolourable core is supported on low vertices at both lower ranks. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

def NoGoodColour {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ c : Fin n → Fin n → Bool, GoodEdgeColoring G c

theorem exists_minimal_uncolourable_core {n : Nat} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hn : NoGoodColour G) :
    ∃ Q : SimpleGraph (Fin n), Q ≤ G ∧ Q.CliqueFree 4 ∧ NoGoodColour Q ∧
      (∀ J : SimpleGraph (Fin n), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
        ∃ c, GoodEdgeColoring J c) ∧ ∀ v, 0<Q.degree v → 8≤Q.degree v := by
  classical
  let P (k : Nat) := ∃ Q : SimpleGraph (Fin n), Q ≤ G ∧ NoGoodColour Q ∧ Q.edgeFinset.card=k
  have hex : ∃ k, P k := ⟨_,G,le_rfl,hn,rfl⟩
  obtain ⟨Q,hQ,hnQ,hsize⟩ := Nat.find_spec hex
  have h4 := hG.anti hQ
  have hMin (J : SimpleGraph (Fin n)) (hJ : J ≤ Q) (hs : J.edgeFinset.card < Q.edgeFinset.card) :
      ∃ c, GoodEdgeColoring J c := by
    by_contra no
    have h := Nat.find_min' hex (show P J.edgeFinset.card from ⟨J,hJ.trans hQ,no,rfl⟩)
    omega
  refine ⟨Q,hQ,h4,hnQ,hMin,?_⟩
  intro v hp
  by_contra! hd
  let J := Q.deleteIncidenceSet v
  have hE := Q.card_edgeFinset_deleteIncidenceSet v
  have hL := Q.degree_le_card_edgeFinset (v:=v)
  have hlt : J.edgeFinset.card < Q.edgeFinset.card := by dsimp [J]; omega
  obtain ⟨c,hc⟩ := hMin J (Q.deleteIncidenceSet_le v) (by
    convert! hlt using 1 <;> congr 3 <;> apply Subsingleton.elim)
  obtain ⟨c',hc',_⟩ := exists_restore_color Q v h4 (by omega)
    Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 c hc
  exact hnQ ⟨c',hc'⟩

theorem rank_ten_eleven_low_ramsey_core (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4)
    (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10 ∨ G.indepNum=11) :
    ∃ Q : SimpleGraph (Fin 67), Q ≤ nonbareGraph G (Function.Embedding.refl _) ∧ Q.CliqueFree 4 ∧
      NoGoodColour Q ∧ (∀ J : SimpleGraph (Fin 67), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
        ∃ c, GoodEdgeColoring J c) ∧ ∀ v, 0<Q.degree v → 8≤Q.degree v ∧ bareDegree G v≤5 := by
  classical
  let B := nonbareGraph G (Function.Embedding.refl (Fin 67))
  have hSub : B≤G := nonbareGraph_le G (Function.Embedding.refl _)
  have hno : NoGoodColour B := rank_ten_eleven_original_noncolourable G hG hc hn ha
  obtain ⟨Q,hQ,h4,hR,hMin,hD⟩ := exists_minimal_uncolourable_core (hG.anti hSub) hno
  refine ⟨Q,hQ,h4,hR,hMin,?_⟩
  intro v hp
  have hd := hD v hp
  have hq := Q.degree_le_of_le (v:=v) hQ
  have hs := ordinary_degree_split G v
  have bound : G.degree v≤13 := by
    simpa using hn (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  change B.degree v + bareDegree G v = G.degree v at hs
  exact ⟨hd,by omega⟩

#print axioms exists_minimal_uncolourable_core
#print axioms rank_ten_eleven_low_ramsey_core
end Erdos151.Order67.G14