import Order67ResidualDensityRootAtlas
import Order67OrdinaryMissedSetTransfer

/-! Each of the three eight-vertex Ramsey residuals contains a safe five-set in its complement. -/
namespace Erdos151.Order67
open Finset SimpleGraph

private def safeWitnessTest {n : Nat} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (T : Finset (Fin n)) : Bool :=
  let L := (List.finRange n).filter fun x => decide (x∈T)
  L.all fun a => L.all fun b => if F.Adj a b then
    (L.all fun c => !(decide (F.Adj a c) && decide (F.Adj b c))) &&
    ((List.finRange n).any fun w => decide (F.Adj w a) && decide (F.Adj w b))
    else true

private theorem safe_of_witness_test {n : Nat} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (T : Finset (Fin n)) (ht : safeWitnessTest F T = true) : Safe F T := by
  let L := (List.finRange n).filter fun x => decide (x∈T)
  have hmem {i : Fin n} (hi : i∈T) : i∈L := List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩
  have hrow a (ha : a∈T) b (hb : b∈T) (hab : F.Adj a b) :
      (L.all fun c => !(decide (F.Adj a c) && decide (F.Adj b c))) = true ∧
      ((List.finRange n).any fun w => decide (F.Adj w a) && decide (F.Adj w b)) = true := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp ht a (hmem ha)) b (hmem hb)
    simpa only [if_pos hab,Bool.and_eq_true] using h
  constructor
  · intro a ha b hb c hc ⟨hab,hac,hbc⟩
    have h := List.all_eq_true.mp (hrow a ha b hb hab).1 c (hmem hc)
    simp [hac,hbc] at h
  · intro a ha b hb ⟨hab,hn⟩
    obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (hrow a ha b hb hab).2
    have hf := Bool.and_eq_true_iff.mp hw
    exact hn ⟨w,of_decide_eq_true hf.1,of_decide_eq_true hf.2⟩


private theorem safe_five_in_eight_template (i : Fin 410) (hi : i.val ∈ residualAtlasGood8) :
    ∃ T : Finset (Fin 8), T.card=5 ∧ Safe (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[]))ᶜ T := by
  simp only [residualAtlasGood8,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h | h | h
  · rw [h]
    refine ⟨{0,2,3,4,7},by decide,?_⟩
    apply safe_of_witness_test
    decide +kernel
  · rw [h]
    refine ⟨{0,1,2,5,6},by decide,?_⟩
    apply safe_of_witness_test
    decide +kernel
  · rw [h]
    refine ⟨{0,1,4,5,6},by decide,?_⟩
    apply safe_of_witness_test
    decide +kernel

theorem eight_vertices_independence_two_safe_five (F : SimpleGraph (Fin 8))
    (hF : F.CliqueFree 4) (ha : F.indepNum≤2) :
    ∃ T : Finset (Fin 8), T.card=5 ∧ Safe F T := by
  classical
  have ht : AtlasTriangleFree Fᶜ := by
    intro a b c hab hbc hca
    have hc : Fᶜ.IsNClique 3 ({a,b,c} : Finset (Fin 8)) :=
      is3Clique_iff.mpr ⟨a,b,c,hab,hca.symm,hbc,rfl⟩
    have hi : F.IsIndepSet ({a,b,c} : Finset (Fin 8)) := by simpa only [isClique_compl] using hc.1
    have h := hi.card_le_indepNum.trans ha
    rw [hc.2] at h
    omega
  obtain ⟨i,hi,⟨iso⟩⟩ := residual_atlas_cover_8 Fᶜ ht (by simpa only [compl_compl] using hF)
  obtain ⟨T,h5,hs⟩ := safe_five_in_eight_template i hi
  let Q := atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])
  let e : Qᶜ ↪g F := by simpa only [compl_compl] using Embedding.complEquiv iso.symm.toEmbedding
  have he : F.comap e.toEmbedding = Qᶜ := by ext x y; exact e.map_rel_iff
  refine ⟨T.map e.toEmbedding,by simpa only [card_map] using h5, safe_map_comap e.toEmbedding ?_⟩
  rwa [he]

theorem rank_eleven_nine_independent_missed_at_most_seven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (ha : G.indepNum≤11) (hn : ∀ T, Safe G T → T.card≤13)
    {S D : Finset (Fin 67)} (hi : G.IsIndepSet S) (h9 : S.card=9) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬G.Adj v z) : D.card≤7 := by
  apply ordinary_missed_set_of_residual_exclusion hG ha hn hi hd hx
  intro F hF hA hS
  rw [h9] at hA hS
  obtain ⟨T,ht,hs⟩ := eight_vertices_independence_two_safe_five F hF hA
  have h := hS T hs
  omega

#print axioms safe_five_in_eight_template
#print axioms eight_vertices_independence_two_safe_five
#print axioms rank_eleven_nine_independent_missed_at_most_seven
end Erdos151.Order67
