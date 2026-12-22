import Order67ThirteenHighTwelveNoPEightMixedIsolateOnePairSaturatedRound4
/-! Every other leaf meets a discarded low spoke at the named leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.one_isolate_pair_other_leaves_meet_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1)
    (hM2 : (noPEightPairMembers G H).card = 2) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := noPMixedLeaves G H
    let L := X.biUnion F
    let C := (lows H).filter (Bare G u)
    ∀ y ∈ L \ F p, ∃ l ∈ C \ K.anchors, Bare G y l := by
  intro U X F L C y hy
  have hyL := (mem_sdiff.mp hy).1
  have hyNot := (mem_sdiff.mp hy).2
  obtain ⟨q,hqX,hyF⟩ := mem_biUnion.mp hyL
  have hqp : q ≠ p := fun he => hyNot (he ▸ hyF)
  have hqH := (mem_sdiff.mp hqX).1
  have hyU := (mem_filter.mp hyF).1
  have hyH := (mem_filter.mp hyU).1
  have hy8 := (mem_filter.mp hyU).2
  have hyq := flipBare (mem_filter.mp hyF).2
  have hpy : p ≠ y := fun he => hp8 (he ▸ hy8)
  have hNoAdj : ¬ G.Adj p y := by
    intro h
    have hh := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hyH hy8 hqH hpH hyq h.symm
    exact hqp hh
  have hSat := K.one_isolate_pair_saturated_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hI1 hM2
  have hyJ := hSat.2.2.1 q hqX hqp hyF
  let M := H.filter (fun t => ∀ l ∈ C, ¬ G.Adj t l)
  have hClique : G.IsClique M := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP huH hu8
  have hpM : p ∈ M := by
    apply mem_filter.mpr
    refine ⟨hpH,?_⟩
    intro l hl hpl
    have hul := (mem_filter.mp hl).2
    exact hup.2 ⟨l,hul.1.symm,hpl.symm⟩
  have hSome : ∃ l ∈ C, G.Adj y l := by
    by_contra hn
    have hyM : y ∈ M := by
      apply mem_filter.mpr
      refine ⟨hyH,?_⟩
      intro l hl hyl
      exact hn ⟨l,hl,hyl⟩
    exact hNoAdj (hClique hpM hyM hpy)
  obtain ⟨l,hlC,hyl⟩ := hSome
  have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp hlC).1).2
  have hylBare := rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hy8 hlH hyl
  have hlJ : l ∉ K.anchors := fun hlJ => K.indep hyJ hlJ hyl.ne hyl
  exact ⟨l,mem_sdiff.mpr ⟨hlC,hlJ⟩,hylBare⟩
#print axioms EightMixedProbe.one_isolate_pair_other_leaves_meet_round4
end Erdos151.Order67
