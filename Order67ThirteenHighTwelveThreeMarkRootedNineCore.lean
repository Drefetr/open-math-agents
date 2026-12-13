import Order67ThirteenHighTwelvePositiveNineCoreOriginal
import Order67ThirteenHighTwelveThreeMarksSmallDegree
import Order67ThirteenHighTwelveThreeMarkSubcubic

/-! Delete a specified six- or seven-spoke high and label the other nine unmarked highs.
Every edge of the deleted high is recorded on one independent atlas row. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_three_marks_rooted_nine_core {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=3 →
    ∃ (x : Fin 67) (k : Fin 1897) (e : Fin 9 ↪ Fin 67) (A : Finset (Fin 9)),
      x ∈ H \ M ∧ 6 ≤ spokes G H x ∧ bareDegree G x ≤ 9 ∧
      univ.map e = (H \ M).erase x ∧
      (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      A.map e = H.filter (Bare G x) ∧ AtlasIndependentMask (atlasGraphAtNine k) A ∧
      A.card ≤ 3 ∧ ((∀ z ∈ H \ M, bareContacts G H z ≤ 3) → spokes G H x=7 ∧ A.card ≤ 2) := by
  intro H M hm
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha (show 1 ≤ M.card by omega)
  let U := H \ M
  have select : ∃ x ∈ U, 6 ≤ spokes G H x ∧ bareContacts G H x ≤ 3 ∧
      ((∀ z ∈ U, bareContacts G H z ≤ 3) → spokes G H x=7 ∧ bareContacts G H x ≤ 2) := by
    by_cases hSub : ∀ z ∈ U, bareContacts G H z ≤ 3
    · obtain ⟨x,hx,h7,h2⟩ := AfterIsolation.rank_twelve_original_three_mark_subcubic_needs_seven hG hc hn ha hm hSub
      change spokes G H x=7 at h7
      change bareContacts G H x≤2 at h2
      exact ⟨x,hx,by omega,by omega,fun _ => ⟨h7,h2⟩⟩
    · obtain ⟨x,hx,hOff,h6,h3⟩ := AfterIsolation.rank_twelve_original_three_marks_small_unmarked_degree hG hc hn ha hm
      exact ⟨x,mem_sdiff.mpr ⟨hx,fun hv => hOff (mem_filter.mp hv).2⟩,h6,h3,fun hr => (hSub hr).elim⟩
  obtain ⟨x,hx,h6,h3,hSub⟩ := select
  have hH : H.card=13 := hc
  have hU : U.card=10 := by
    change (H \ M).card=10
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hm]
  have hX : (U.erase x).card=9 := by rw [card_erase_of_mem hx,hU]
  obtain ⟨k,e,he,hAdj⟩ := label_bare_cut (G := G) hX atlasGraphAtNine every_triangle_free_fin9_is_atlas_representative
  let A := univ.filter fun i : Fin 9 => Bare G x (e i)
  have hImg : A.map e = H.filter (Bare G x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      have hv : e i ∈ U.erase x := he ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp hv).2).1,(mem_filter.mp hi).2⟩
    · intro hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyM : y ∉ M := fun ht => (h.1 y hyH (mem_filter.mp ht).2).1 x (mem_sdiff.mp hx).1 hxy.1.symm
      have hv : y ∈ U.erase x := mem_erase.mpr ⟨hxy.1.ne.symm,mem_sdiff.mpr ⟨hyH,hyM⟩⟩
      rw [← he] at hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hxy⟩,rfl⟩
  have hEq : A.card=bareContacts G H x := by
    change A.card=(H.filter (Bare G x)).card
    rw [← hImg,card_map]
  have hCut := (h.2 x (mem_sdiff.mp hx).1).2
  change 10 ≤ bareDegree G x → bareDegree G x + spokes G H x ≤ 15 at hCut
  refine ⟨x,k,e,A,hx,h6,by omega,he,hAdj,hImg,?_,hEq.trans_le h3,?_⟩
  · intro i hi j hj hij
    have hb := (hAdj i j).mp hij
    exact hb.2 ⟨x,(mem_filter.mp hi).2.1,(mem_filter.mp hj).2.1⟩
  · intro hr
    obtain ⟨hs,hd⟩ := hSub hr
    exact ⟨hs,hEq.trans_le hd⟩

#print axioms rank_twelve_original_three_marks_rooted_nine_core
end Erdos151.Order67.HighCut
