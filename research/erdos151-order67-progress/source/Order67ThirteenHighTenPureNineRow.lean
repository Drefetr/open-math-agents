import Order67ThirteenHighTenSpokesSevenClose
import Order67ManyHighUpperGrades

/-! Every enlargement of a bare (9,6) row retains its three old highs. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (effective spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem nine_six_enlargement_shape (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G x) J) :
    (J ∩ H).card = 5 ∧ bareRow G x ∩ H ⊆ J ∧ J \ bareRow G x ⊆ H ∧
      44 ≤ ∑ y ∈ J ∩ H, bareDegree G y := by
  let A := bareRow G x
  have hA9 : A.card = 9 := (bare_row_card x).trans hx9
  have hJ10 : J.card = 10 := by rw [hStep.size,hA9]
  have hLoc := ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)
  have hF : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLoc hJ10
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change (A ∩ H).card + spokes G H x = bareDegree G x at hCut
  have hA3 : (A ∩ H).card = 3 := by omega
  have hRet := card_sdiff_add_card_inter A J
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hInc : (A ∩ J).card ≤ bareContacts G J x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨(mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩)
  have hxJ : x ∉ J := by
    intro hxJ
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G J x by omega)
    obtain ⟨hyJ,hxy⟩ := mem_filter.mp hy
    exact hJ hxJ hyJ hxy.1.ne hxy.1
  have hxO : x ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
  have hEx := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y - 2)
    (fun _ _ => Nat.zero_le _) hxO
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ y ∈ J, bareDegree G y) = effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  have hCap := ctx.raw_partition_bound J
  have hHigh := sum_le_sum (s := J ∩ H) (fun y hy => hTop y (mem_inter.mp hy).2)
  rw [sum_const,smul_eq_mul] at hHigh
  have hPart := card_sdiff_add_card_inter J H
  have h5 : (J ∩ H).card = 5 := by omega
  obtain ⟨hKept,_,hNew⟩ := enlargement_chain_of_full_high_gain hChain (by rw [h5,hA3])
  exact ⟨h5,hKept,hNew,by omega⟩

theorem nine_six_bare_row_dominates (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hTop : ∀ y ∈ H, bareDegree G y ≤ 9) (hx9 : bareDegree G x = 9) (hx6 : spokes G H x = 6) :
    ∀ y ∉ bareRow G x, ∃ z ∈ bareRow G x, G.Adj y z := by
  intro y hy
  by_contra! hMiss
  let A := bareRow G x
  let J := insert y A
  have hInd : G.IsIndepSet J := indep_insert_of_misses (bare_row_independent x) hMiss
  have hNone : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert y A)
  have hStep : OrdinaryEnlargementStep G A J := by
    refine ⟨card_insert_of_notMem hy,by rw [hNone,card_empty]; decide,?_⟩
    simp [hNone]
  have h5 := (nine_six_enlargement_shape ctx hAlpha hTop hx9 hx6 hInd hStep).1
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  change (A ∩ H).card + spokes G H x = bareDegree G x at hCut
  have hSub : J ∩ H ⊆ insert y (A ∩ H) := by
    intro z hz
    obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzI with he | hzA
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA,hzH⟩)
  have hc := (card_le_card hSub).trans (card_insert_le _ _)
  omega

#print axioms nine_six_enlargement_shape
#print axioms nine_six_bare_row_dominates
end Erdos151.Order67.RankTenJoint
