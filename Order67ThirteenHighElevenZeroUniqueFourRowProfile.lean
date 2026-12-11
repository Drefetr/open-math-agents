import Order67ThirteenHighElevenZeroUniqueFourGraphDemand
import Order67ThirteenHighElevenIsolatedBudget
import Order67ThirteenHighElevenZeroUniqueFourASpoke

/-! The unique four-spoke hub's own maximum row realizes the full column profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_hub_row_column_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoD : ∀ s ∈ H.filter (Bare G p), bareDegree G s = 10 → spokes G H s ≠ 6) :
    let S := H.filter (Bare G p)
    let W := H \ insert p (H.filter (Bare G p))
    (∀ w ∈ W, bareContacts G S w ≤ 3) ∧
      (W.filter (fun w => 3 ≤ bareContacts G S w)).card ≤ 1 ∧
      (∑ w ∈ W, bareContacts G S w) ≤
        8 + (∑ s ∈ S, (7 - spokes G H s)) := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let B := bareRow G p
  have hSrow : S = H.filter (Bare G p) := rfl
  have hpS : p ∉ S := by
    intro hp
    exact (mem_filter.mp hp).2.1.ne rfl
  have hS7 : S.card = 7 := by
    obtain ⟨hCut, hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRow] at hCut
    change bareContacts G H p + spokes G H p = bareDegree G p at hCut
    have hContact : bareContacts G H p = S.card := by
      change (H.filter (Bare G p)).card = S.card
      rw [hSrow]
    rw [hContact, hp11, hp4] at hCut
    omega
  have hW5 : W.card = 5 := by
    have hIns : (insert p S).card = 8 := by rw [card_insert_of_notMem hpS, hS7]
    have hSub : insert p S ⊆ H := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxS
      · exact hpH
      · exact (mem_filter.mp hxS).1
    have hCard := card_sdiff_add_card_inter H (insert p S)
    have hInter : H ∩ insert p S = insert p S := inter_eq_right.mpr hSub
    rw [hInter, hIns, hH] at hCard
    change W.card + 8 = 13 at hCard
    omega
  have hpW : p ∉ W := by simp [W]
  have hDisjSW : Disjoint S W := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxW
    exact (mem_sdiff.mp hxW).2 (mem_insert_of_mem hxS)
  have hSplit : H = insert p S ∪ W := by
    ext x
    constructor
    · intro hxH
      by_cases hxp : x = p
      · exact mem_union_left _ (mem_insert.mpr (Or.inl hxp))
      · by_cases hxS : x ∈ S
        · exact mem_union_left _ (mem_insert_of_mem hxS)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hxH, fun hi =>
            (mem_insert.mp hi).elim hxp hxS⟩)
    · intro hx
      rcases mem_union.mp hx with hxIns | hxW
      · exact (mem_insert.mp hxIns).elim (fun heq => heq ▸ hpH) (fun hxS => (mem_filter.mp hxS).1)
      · exact (mem_sdiff.mp hxW).1
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hBsize : B.card = 11 := by
    rw [TwelveHighUpper.bare_row_card, hp11]
  have hBhigh : B ∩ H = S := by
    ext x
    simp [B, S, bareRow, and_comm]
  have hBHighCard : (B ∩ H).card = 7 := by rw [hBhigh, hS7]
  have hBlowCard : (B \ H).card = 4 := by
    have := card_sdiff_add_card_inter B H
    rw [hBsize, hBHighCard] at this
    omega
  have hLowRaw : (∑ x ∈ B \ H, bareDegree G x) ≤ 20 := by
    calc
      _ ≤ ∑ _x ∈ B \ H, (5 : ℕ) := sum_le_sum fun x hx =>
        c.lowGrade x (mem_sdiff.mp hx).2
      _ = 20 := by simp [sum_const, smul_eq_mul, Nat.mul_comm, hBlowCard]
  have hRawUpper : (∑ x ∈ B, bareDegree G x) ≤
      20 + ∑ s ∈ S, bareDegree G s := by
    have hSplitSum := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left, hBhigh] at hSplitSum
    change (∑ x ∈ B \ H, bareDegree G x) +
      (∑ s ∈ S, bareDegree G s) = ∑ x ∈ B, bareDegree G x at hSplitSum
    omega
  have hLocal : OrdinaryLocal G B :=
    ordinary_local_of_maximum_independent hBInd (hBsize.trans hAlpha.symm)
  have hEff : 74 ≤ effective G B :=
    effective_floor_at_local_eleven c.fourFree c.no14 hBInd hLocal hBsize
  have hpNotB : p ∉ B := by
    intro hpB
    exact (mem_filter.mp hpB).2.1.ne rfl
  have hpContacts : bareContacts G B p = 11 := by
    change (B.filter (Bare G p)).card = 11
    have hFilt : B.filter (Bare G p) = B := by
      ext x
      simp [B, bareRow]
    rw [hFilt, hBsize]
  have hWNotB : ∀ w ∈ W, w ∉ B := by
    intro w hw hBw
    have hwH := (mem_sdiff.mp hw).1
    have hwS : w ∈ S := by
      have : w ∈ B ∩ H := mem_inter.mpr ⟨hBw, hwH⟩
      rw [hBhigh] at this
      exact this
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem hwS)
  have hSsubB : S ⊆ B := by
    intro s hs
    have : s ∈ B ∩ H := by rw [hBhigh]; exact hs
    exact (mem_inter.mp this).1
  have hProf := rank_eleven_zero_unique_four_graph_column_profile_from_row
    c hH hAlpha hZero hSplit hpW hDisjSW hSrow hS7
    (by
      have h := rank_eleven_zero_unique_four_center_profile c hH hAlpha hZero
        hpH hp11 hp4 hSrow hS7 hBhigh
      have hDelta := h.1
      change (∑ s ∈ B ∩ H, (7 - spokes G H s)) ≤ 3 at hDelta
      rw [hBhigh] at hDelta
      exact hDelta)
    (fun s hs => hNoD s hs)
    hUnique
    hBInd hEff hRawUpper hpNotB hpContacts hWNotB hSsubB
  simpa [S, W] using hProf

#print axioms rank_eleven_zero_unique_four_hub_row_column_profile

open Classical in
theorem rank_eleven_zero_unique_four_hub_row_has_A_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4) :
    ∃ s ∈ H.filter (Bare G p), bareDegree G s = 9 ∧ spokes G H s = 7 := by
  let S := H.filter (Bare G p)
  let B := bareRow G p
  have hpS : p ∉ S := by
    intro hp
    exact (mem_filter.mp hp).2.1.ne rfl
  have hS7 : S.card = 7 := by
    obtain ⟨hCut, hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [hRow] at hCut
    change bareContacts G H p + spokes G H p = bareDegree G p at hCut
    have hContact : bareContacts G H p = S.card := by
      change (H.filter (Bare G p)).card = S.card
      rfl
    rw [hContact, hp11, hp4] at hCut
    omega
  have hBhigh : B ∩ H = S := by
    ext x
    simp [B, S, bareRow, and_comm]
  obtain ⟨hDelta, hSum⟩ := rank_eleven_zero_unique_four_center_profile
    c hH hAlpha hZero hpH hp11 hp4 rfl hS7 hBhigh
  have hDeltaS : (∑ s ∈ S, (7 - spokes G H s)) ≤ 3 := by
    unfold sevenDeficit at hDelta
    rw [hBhigh] at hDelta
    exact hDelta
  have hSpoke : ∀ s ∈ S, spokes G H s ≤ 7 := by
    intro s hs
    have hsH := (mem_filter.mp hs).1
    have hc := c.spokesCap s hsH
    have hc8 : spokes G H s ≠ 8 := by
      intro hc8
      have hm : s ∈ isolates G H := by
        change s ∈ H.filter (fun x => spokes G H x = 8)
        exact mem_filter.mpr ⟨hsH, hc8⟩
      have : (isolates G H).card > 0 := card_pos.mpr ⟨s, hm⟩
      omega
    omega
  have hPoint : ∀ s ∈ S, bareDegree G s ≤ 9 + (7 - spokes G H s) := by
    intro s hs
    exact rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_filter.mp hs).1
  exact rank_eleven_zero_unique_four_exists_A_spoke S (bareDegree G) (spokes G H)
    hS7 hSpoke hPoint hDeltaS hSum

#print axioms rank_eleven_zero_unique_four_hub_row_has_A_spoke
end Erdos151.Order67
