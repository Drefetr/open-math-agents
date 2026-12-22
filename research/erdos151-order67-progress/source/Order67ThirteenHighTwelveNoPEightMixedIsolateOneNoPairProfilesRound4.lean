import Order67ThirteenHighTwelveNoPEightMixedIsolateOneLeafGradeRound4
/-! With one isolate and no pair, the five center leaf counts have two possible profiles. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_no_pair_profiles_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM0 : (noPEightPairMembers G H).card = 0) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := noPMixedLeaves G H
    let D := X.filter (fun p => (F p).card = 2)
    let Z := X.filter (fun p => (F p).card = 0)
    X.card = 5 ∧ Z.card ≤ 1 ∧ D.card = Z.card + 2 ∧
      (∀ p ∈ X, (F p).card ≤ 2) := by
  intro U X F D Z
  have hX5 : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 8 from h8,hH]
  have hCap (p : Fin 67) (hpX : p ∈ X) : (F p).card ≤ 2 := by
    by_cases hh : (F p).Nonempty
    · obtain ⟨u,hu⟩ := hh
      have huU := (mem_filter.mp hu).1
      have huH := (mem_filter.mp huU).1
      have hu8 := (mem_filter.mp huU).2
      have hpu := (mem_filter.mp hu).2
      have hpH := (mem_sdiff.mp hpX).1
      have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨hpH,he⟩)
      obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 (flipBare hpu).1
      exact (K.one_isolate_leaf_grade_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 (flipBare hpu) hI1).1
    · have he : F p = ∅ := not_nonempty_iff_eq_empty.mp hh
      rw [he,card_empty]
      omega
  have hPartition := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ p ∈ X, (F p).card) + (noPEightPairMembers G H).card + (noPEightIsolates G H).card at hPartition
  change U.card = 8 at h8
  have hSum7 : (∑ p ∈ X, (F p).card) = 7 := by omega
  have hPoint (p : Fin 67) (hp : p ∈ X) :
      (F p).card + (if (F p).card = 0 then 1 else 0) =
        1 + (if (F p).card = 2 then 1 else 0) := by
    have hc := hCap p hp
    split_ifs <;> omega
  have hSum := sum_congr rfl hPoint
  rw [sum_add_distrib,sum_add_distrib] at hSum
  have hZsum : (∑ p ∈ X, if (F p).card = 0 then (1 : Nat) else 0) = Z.card := by
    rw [sum_boole]
    rfl
  have hDsum : (∑ p ∈ X, if (F p).card = 2 then (1 : Nat) else 0) = D.card := by
    rw [sum_boole]
    rfl
  rw [hZsum,hDsum,sum_const,smul_eq_mul,mul_one,hX5,hSum7] at hSum
  have hDis : Disjoint D Z := by
    apply Finset.disjoint_left.mpr
    intro p hpD hpZ
    have h2 := (mem_filter.mp hpD).2
    have h0 := (mem_filter.mp hpZ).2
    omega
  have hSub : D ∪ Z ⊆ X := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).1
    · exact (mem_filter.mp hp).1
  have hCard := card_le_card hSub
  rw [card_union_of_disjoint hDis,hX5] at hCard
  exact ⟨hX5,by omega,by omega,hCap⟩
#print axioms no_p_eight_one_isolate_no_pair_profiles_round4
end Erdos151.Order67
