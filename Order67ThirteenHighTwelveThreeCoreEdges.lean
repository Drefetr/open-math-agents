import Order67ThirteenHighTwelveActualCandidateRows
import Order67ThirteenHighTwelveCoreWords
import Order67ThirteenHighTwelvePackedRowsCorrect
import Order67ThirteenHighTwelveCovered3Core1
import Order67ThirteenHighTwelveCovered3Core2

/-! If three highs are omitted by an original zero-mark maximum, all three bare edges are absent. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

theorem three_core_possible_has_no_edges (B : SimpleGraph (Fin 3)) (hB : B ∈ smallCoreList 3)
    (m : Fin 10 → Nat) (hm : Monotone m) (hb : ∀ j, m j < 2^3)
    (hp : CutPossible (by decide : 3+10=13) B m) : ∀ i j, ¬ B.Adj i j := by
  obtain ⟨k,hWord⟩ := core_words_cover (by decide : 2 ≤ 3) (by decide : 3 ≤ 5) hB
  have hCand := actual_cut_candidate_rows (by decide : 3+10=13) B m hm hb hWord hp
  have rule (cover : ∀ rows, CandidateRows 3 (row (coreWords 3) k) rows →
      ∃ p, packedCutCheck 3 (row (coreWords 3) k) (packMasks rows) p = true) : False :=
    cut_impossible_of_packed_coverage (by decide : 3 ≤ 5) hWord hCand cover hp
  change Fin 3 at k
  fin_cases k
  · intro i j hij
    have he := (hWord i j).mpr hij
    change (packedMask 0 i.val).testBit j.val = true at he
    simp [packedMask] at he
  · exact (rule (fun _ hh => packed_3_1_candidate_rejected hh)).elim
  · exact (rule (fun _ hh => packed_3_2_candidate_rejected hh)).elim

theorem rank_twelve_three_omitted_highs_have_no_bare_edges {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) → (H \ I).card = 3 →
    ∀ x ∈ H \ I, ∀ y ∈ H \ I, ¬ Bare G x y := by
  intro H hSp hc3
  obtain ⟨r,w,hw,B,m,he,heW,_,_,hB,hm,hb,⟨o,ho,hAdj⟩,hp⟩ :=
    labelled_small_cut_of_given_maximum hG hc hNo ha hI hn hSp
  change r = (H \ I).card at he
  have hr : r = 3 := he.trans hc3
  clear he heW
  subst r
  have hw' : w = 10 := by omega
  subst w
  have none := three_core_possible_has_no_edges B hB m hm hb hp
  intro x hx y hy
  change univ.map o = H \ I at ho
  rw [← ho] at hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  exact fun h => none i j ((hAdj i j).mpr h)

#print axioms three_core_possible_has_no_edges
#print axioms rank_twelve_three_omitted_highs_have_no_bare_edges
end Erdos151.Order67.RankTwelveSupport
