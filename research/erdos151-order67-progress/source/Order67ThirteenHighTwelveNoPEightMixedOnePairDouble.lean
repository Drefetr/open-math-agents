import Order67ThirteenHighTwelveNoPEightMixedCounts

/-! A double center with one pair uses an inactive companion and its whole high row consists of its leaves. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem one_pair_double_constraints {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hM2 : (noPEightPairMembers G H).card = 2) (hp2 : (noPMixedLeaves G H p).card = 2) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    (K.anchors ∩ U).card = 5 ∧ bareDegree G p = 9 ∧ spokes G H p = 7 ∧ H.filter (Bare G p) = L p ∧
      ∃ z ∈ X.erase p, (L z).card = 0 ∧ K.anchors ∩ X = {p,z} ∧ bareDegree G z = 9 ∧ spokes G H z = 7 := by
  intro U X L
  have hCap := K.omitted_leaf_pair_capacity ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change (L p).card + (noPEightPairMembers G H).card / 2 + (K.anchors ∩ U).card ≤ 8 at hCap
  have hK : (K.anchors ∩ U).card = 5 ∨ (K.anchors ∩ U).card = 6 := K.mark_count
  have hpL : (L p).card = 2 := hp2
  have hFive : (K.anchors ∩ U).card = 5 := by omega
  obtain ⟨z,hz,hT⟩ := K.five_exterior_pair hH h8 huH hu8 hpH hp8 hFive
  have hCount := (K.five_companion_leaf_count ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hFive hz hT).2
  change (L p).card + (L z).card + (noPEightPairMembers G H).card / 2 = 3 at hCount
  have hpT : p ∈ K.anchors ∩ X := hT.symm ▸ mem_insert_self _ _
  have hzT : z ∈ K.anchors ∩ X := hT.symm ▸ mem_insert_of_mem (mem_singleton_self z)
  have hType := K.five_center_grade ctx hH hAlpha hP h8 hpH hup hFive
  obtain ⟨hpB,hpSp⟩ := hType p hpT
  obtain ⟨hzB,hzSp⟩ := hType z hzT
  have hRow : H.filter (Bare G p) = L p := by
    apply (eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _) : L p ⊆ H.filter (Bare G p)) ?_).symm
    obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRow] at hCut
    change bareContacts G H p ≤ (L p).card
    omega
  exact ⟨hFive,hpB,hpSp,hRow,z,hz,by omega,hT,hzB,hzSp⟩

open Classical in
theorem one_pair_double_no_other_inactive {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p z : Fin 67}
    (K : EightMixedProbe G H u p) (huH : u ∈ H) (hu8 : spokes G H u = 8) (hup : Bare G u p)
    (hFive : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 5)
    (hRow : H.filter (Bare G p) = noPMixedLeaves G H p) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    K.anchors ∩ X = {p,z} → ∀ q ∈ X, (noPMixedLeaves G H q).card = 0 → q = z := by
  intro U X hT q hq hq0
  obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hq
  have hqp : q ≠ p := by
    intro he
    have hpu : u ∈ H.filter (Bare G p) := mem_filter.mpr ⟨huH,RankTwelveCrossing.flipBare hup⟩
    have hPos : 0 < (noPMixedLeaves G H q).card := card_pos.mpr ⟨u,he.symm ▸ (hRow ▸ hpu)⟩
    omega
  by_contra hqz
  have hqJ : q ∉ K.anchors := by
    intro h
    have hh := hT ▸ (show q ∈ K.anchors ∩ X from mem_inter.mpr ⟨h,hq⟩)
    simp [hqp,hqz] at hh
  have hqu : q ≠ u := fun h => hqU (h.symm ▸ (show u ∈ U from mem_filter.mpr ⟨huH,hu8⟩))
  have hCol := (K.five_spokes_and_columns hFive).2 q (mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqJ⟩⟩)
  change (if q ∈ U then 1 else 2) ≤ bareContacts G (K.anchors ∩ H) q at hCol
  rw [if_neg hqU] at hCol
  have hSplit := K.exterior_column_split q
  change _ = (K.anchors ∩ noPMixedLeaves G H q).card + bareContacts G (K.anchors ∩ X) q at hSplit
  rw [hT] at hSplit
  have hL0 : noPMixedLeaves G H q = ∅ := card_eq_zero.mp hq0
  rw [hL0,inter_empty,card_empty,zero_add] at hSplit
  have hNo : ¬ Bare G q p := by
    intro h
    have hqL : q ∈ noPMixedLeaves G H p := hRow ▸ mem_filter.mpr ⟨hqH,RankTwelveCrossing.flipBare h⟩
    exact hqU (mem_filter.mp hqL).1
  have hAtMost : bareContacts G ({p,z} : Finset (Fin 67)) q ≤ 1 := by
    apply (card_le_card (show ({p,z} : Finset (Fin 67)).filter (Bare G q) ⊆ {z} from ?_)).trans_eq (card_singleton z)
    intro a ha
    obtain ⟨ha,hBare⟩ := mem_filter.mp ha
    rcases mem_insert.mp ha with rfl | h
    · exact (hNo hBare).elim
    · exact h
  omega

#print axioms one_pair_double_constraints
#print axioms one_pair_double_no_other_inactive
end Erdos151.Order67.EightMixedProbe
