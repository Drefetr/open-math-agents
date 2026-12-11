import Order67ThirteenHighTwelveNoPEightMixedIsolateOneLeafGradeRound4
/-! A double center's probe pays for every missing exterior crossing. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem EightMixedProbe.one_isolate_single_exterior_crossing_budget_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1)
    (hM0 : (noPEightPairMembers G H).card = 0) (hSingle : (noPMixedLeaves G H p).card = 1) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := noPMixedLeaves G H
    (7 - spokes G H p) +
      (∑ q ∈ X.erase p, (2 - (F q).card - (if Bare G q p then 1 else 0))) ≤ 1 := by
  intro U X F
  let J := K.anchors
  let S := J ∩ H
  let T := J ∩ X
  let O := (H \ J).erase u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let short : Fin 67 → Nat := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let deficit : Fin 67 → Nat := fun q => 2 - (F q).card - (if Bare G q p then 1 else 0)
  obtain ⟨_,hPositive,_⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hJ6 : (J ∩ U).card = 6 := hPositive (by omega : 0 < (noPEightIsolates G H).card)
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨K.center_selected,hpX⟩
  have hWidth := (K.exterior_crossing_lower hH h8 huH hu8).1
  change T.card + (J ∩ U).card = 7 at hWidth
  have hT1 : T.card = 1 := by omega
  have hT : T = {p} := by
    obtain ⟨r,hr⟩ := card_eq_one.mp hT1
    have he : p = r := by rw [hr] at hpT; exact mem_singleton.mp hpT
    simpa [he] using hr
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hU2 : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change U.card = 8 at h8
    omega
  have huUJ : u ∈ U \ J := mem_sdiff.mpr ⟨huU,K.root_omitted⟩
  have hOne : ((U \ J).erase u).card = 1 := by rw [card_erase_of_mem huUJ,hU2]
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((U \ J).erase u).card)
  have hzu := (mem_erase.mp hz).1
  have hzUJ := (mem_erase.mp hz).2
  have hzU := (mem_sdiff.mp hzUJ).1
  have hzJ := (mem_sdiff.mp hzUJ).2
  have hzH := (mem_filter.mp hzU).1
  have hzO : z ∈ O := mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
  have huF : u ∈ F p := mem_filter.mpr ⟨huU,RankTwelveCrossing.flipBare hup⟩
  change (F p).card = 1 at hSingle
  have hF : F p = {u} := by
    obtain ⟨t,ht⟩ := card_eq_one.mp hSingle
    have he : u = t := by rw [ht] at huF; exact mem_singleton.mp huF
    simpa [he] using ht
  have hzNo : bareContacts G S z = 0 := by
    have hEmpty : S.filter (Bare G z) = ∅ := by
      ext t
      constructor
      · intro ht
        have htS := (mem_filter.mp ht).1
        have hzt := (mem_filter.mp ht).2
        have htJ := (mem_inter.mp htS).1
        have htH := (mem_inter.mp htS).2
        by_cases htU : t ∈ U
        · have hzM : z ∈ noPEightPairMembers G H := mem_filter.mpr
            ⟨hzU,card_pos.mpr ⟨t,mem_filter.mpr ⟨htU,hzt⟩⟩⟩
          have hh : 0 < (noPEightPairMembers G H).card := card_pos.mpr ⟨z,hzM⟩
          omega
        · have htT : t ∈ T := mem_inter.mpr ⟨htJ,mem_sdiff.mpr ⟨htH,htU⟩⟩
          rw [hT] at htT
          have he := mem_singleton.mp htT
          subst t
          have hzF : z ∈ F p := mem_filter.mpr ⟨hzU,RankTwelveCrossing.flipBare hzt⟩
          rw [hF] at hzF
          exact False.elim (hzu (mem_singleton.mp hzF))
      · intro ht; simp at ht
    change (S.filter (Bare G z)).card = 0
    rw [hEmpty,card_empty]
  have hzShort : short z = 1 := by
    change 2 - bareContacts G S z - (if z ∈ U then 1 else 0) = 1
    simp [hzNo,hzU]
  have hO : X.erase p ⊆ O.erase z := by
    intro q hq
    have hqp := (mem_erase.mp hq).1
    have hqX := (mem_erase.mp hq).2
    have hqH := (mem_sdiff.mp hqX).1
    have hqU := (mem_sdiff.mp hqX).2
    have hqJ : q ∉ J := by
      intro hqJ
      have hqT : q ∈ T := mem_inter.mpr ⟨hqJ,hqX⟩
      rw [hT] at hqT
      exact hqp (mem_singleton.mp hqT)
    have hqu : q ≠ u := fun he => hqU (he ▸ huU)
    have hqz : q ≠ z := fun he => hqU (he ▸ hzU)
    exact mem_erase.mpr ⟨hqz,mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩⟩
  have hColumn (q : Fin 67) (hq : q ∈ X.erase p) :
      bareContacts G S q ≤ (F q).card + (if Bare G q p then 1 else 0) := by
    let B := if Bare G q p then ({p} : Finset (Fin 67)) else ∅
    have hSub : S.filter (Bare G q) ⊆ F q ∪ B := by
      intro t ht
      have htS := (mem_filter.mp ht).1
      have hqt := (mem_filter.mp ht).2
      have htJ := (mem_inter.mp htS).1
      have htH := (mem_inter.mp htS).2
      by_cases htU : t ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨htU,hqt⟩)
      · have htT : t ∈ T := mem_inter.mpr ⟨htJ,mem_sdiff.mpr ⟨htH,htU⟩⟩
        rw [hT] at htT
        have he := mem_singleton.mp htT
        subst t
        exact mem_union_right _ (by simp [B,hqt])
    have hh := card_le_card hSub
    have hb := card_union_le (F q) B
    change bareContacts G S q ≤ (F q ∪ B).card at hh
    have hB : B.card = if Bare G q p then 1 else 0 := by
      by_cases he : Bare G q p <;> simp [B,he]
    rw [hB] at hb
    omega
  have hEach (q : Fin 67) (hq : q ∈ X.erase p) : deficit q ≤ short q := by
    have hqX := (mem_erase.mp hq).2
    have hqNotU := (mem_sdiff.mp hqX).2
    have hh := hColumn q hq
    dsimp [short,deficit]
    simp only [if_neg hqNotU,Nat.sub_zero]
    omega
  have hSum1 := sum_le_sum hEach
  have hSum2 := sum_le_sum_of_subset_of_nonneg (f := short) hO (fun _ _ _ => Nat.zero_le _)
  have hzErase := sum_erase_add O short hzO
  have hBudget := K.budget
  change 10 + δ + bareRemainingExcess G H J u + (∑ x ∈ O, short x) ≤ 2 * (J ∩ U).card at hBudget
  have hpDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
    (mem_inter.mpr ⟨K.center_selected,hpH⟩)
  change 7 - spokes G H p ≤ δ at hpDef
  change (7 - spokes G H p) + (∑ q ∈ X.erase p, deficit q) ≤ 1
  omega
#print axioms EightMixedProbe.one_isolate_single_exterior_crossing_budget_round4
end Erdos151.Order67
