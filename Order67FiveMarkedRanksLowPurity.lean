import Order67FiveMarkedRanksLowProfile
import Order67FiveMarkedRanksBudget


/-! Low purity for the surviving isolated five-hub profiles. -/

namespace Erdos151.Order67.FiveMarkedRanks

open ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem five_isolated_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H)
    {v : Fin 67} (huv : G.Adj u v)
    (hType : (bareDegree G u = 10 ∧ 3 ≤ spokes G H u ∧ spokes G H u ≤ 4) ∨
      (bareDegree G u = 9 ∧ spokes G H u = 6) ∨
      (bareDegree G u = 8 ∧ spokes G H u = 7 ∧ v ∉ H)) :
    Bare G u v := by
  by_contra hNonbare
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let A := bareRow G u
  let I := insert v A
  have hAcard : A.card = bareDegree G u := bare_row_card u
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hICard : I.card = bareDegree G u + 1 := by rw [show I = insert v A from rfl,card_insert_of_notMem hvA,hAcard]
  have hInd : G.IsIndepSet I := indep_insert_of_misses (bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hIwidth : (I ∩ H).card ≤ (A ∩ H).card + 1 := by
    have hSub : I ∩ H ⊆ insert v (A ∩ H) := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA,hxH⟩)
    have hLe := (card_le_card hSub).trans (card_insert_le _ _)
    omega
  have hILow (hv : v ∉ H) : I ∩ H = A ∩ H := by
    ext x
    simp only [I,mem_inter,mem_insert]
    constructor
    · rintro ⟨(rfl | hx),hh⟩
      · exact (hv hh).elim
      · exact ⟨hx,hh⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hInd
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hAllR : bareDegree G u ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J (subset_insert v A))).trans hLost
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at hLe
    omega
  let C := A \ H
  have hCcard : C.card = spokes G H u := by
    have hh := card_sdiff_add_card_inter A H
    change (A \ H).card = spokes G H u
    omega
  have hLowR : spokes G H u ≤ bareContacts G (J \ H) u + m := by
    have hPart := card_sdiff_add_card_inter C J
    have hCsub : C ⊆ I := sdiff_subset.trans (subset_insert v A)
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) u at hLe
    omega
  have huJ := omitted_of_positive_low_contacts hJ (show 0 < bareContacts G (J \ H) u by rcases hType with h | h | h <;> omega)
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
  let S := J ∩ H
  let k := (J ∩ U).card
  let t := (J ∩ X).card
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let r := bareContacts G (J \ H) u
  have hPart : S.card = k + t := by
    have hCut := card_sdiff_add_card_inter S U
    have hEq : S ∩ U = J ∩ U := by
      ext x
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
    rw [hEq,hDiff,Nat.add_comm] at hCut
    exact hCut.symm
  have hK5 : k ≤ 5 := (card_le_card (show J ∩ U ⊆ U from inter_subset_right)).trans hCount.le
  have hK : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ I := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      apply mem_sdiff.mpr ⟨hxJ,?_⟩
      intro hxI
      rcases mem_insert.mp hxI with rfl | hxA
      · exact hIso _ hxH hx8 u hu huv.symm
      · exact hIso x hxH hx8 u hu (mem_filter.mp hxA).2.1.symm
    exact (card_le_card hSub).trans hGain
  have hUGrade (x : Fin 67) (hx : x ∈ H) := (five_isolated_low_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hx).1
  have hGrade (x : Fin 67) (hx : x ∈ H) := (five_isolated_low_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hx).2
  obtain ⟨hRawD,hRawT,_,_⟩ := five_isolated_low_raw (J := J) hLow hUGrade hGrade
    (fun _ hx => five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hx)
  change _ ≤ 5 * J.card + 3 * S.card + d at hRawD
  change _ ≤ 5 * J.card + 3 * S.card + 2 * t at hRawT
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + r + d ≤ 5 * J.card + 16 + 3 * k := by
    have hh := isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
    change effective G J + r + d ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
      (if spokes G H u = 8 then 2 else 0) at hh
    rw [show U.card = 5 from hCount,if_neg (by rcases hType with h | h | h <;> omega : spokes G H u ≠ 8)] at hh
    omega
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hWidth
  change spokes G H u ≤ r + m at hLowR
  have hW8 (hb : bareDegree G u = 8) (hc : spokes G H u = 7) (hv : v ∉ H) :
      S.card ≤ 1 + 2 * m := by rw [hILow hv] at hWidth; omega
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by
    rcases hType with h | h | h <;> omega
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    rcases hType with hT | hT | ⟨hb,hc,hv⟩
    · omega
    · omega
    · have hw := hW8 hb hc hv
      omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hm := hMark 63 hf
    rcases hType with hT | hT | ⟨hb,hc,hv⟩
    · omega
    · omega
    · have hw := hW8 hb hc hv
      omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    rcases hType with hT | hT | ⟨hb,hc,hv⟩
    · omega
    · omega
    · have hw := hW8 hb hc hv
      omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    rcases hType with hT | hT | ⟨hb,hc,hv⟩
    · omega
    · omega
    · have hw := hW8 hb hc hv
      omega
  · have hf := effective_floor_at_independent_thirteen hNo14 hJ h
    have hm := hMark 95 hf
    rcases hType with hT | hT | hT <;> omega

#print axioms five_isolated_low_purity
end Erdos151.Order67.FiveMarkedRanks