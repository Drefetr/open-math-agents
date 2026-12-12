import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67PEmptyFourNoMixedIsolation
import Order67PEmptyIsolatedNearHolderCapacity
import Order67PEmptyFourMaximumCrossings

/-! The isolated four-hub (10,2) star fails the private-holder capacity bound. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_no_ten_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu2 : spokes G H u = 2) (hb : bareDegree G u = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have h4 : U.card = 4 := hCount
  have huX : u ∈ X := mem_sdiff.mpr ⟨hu,fun hh => by have := (mem_filter.mp hh).2; omega⟩
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  have hRow : H.filter (Bare G u) = X.erase u := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxH,hux⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hux.1.ne.symm,mem_sdiff.mpr ⟨hxH,fun hxU =>
        hNoMixed x hxH (mem_filter.mp hxU).2 u hu (by omega) (hSymm hux)⟩⟩
    · change (X.erase u).card ≤ bareContacts G H u
      have hX9 : X.card = 9 := by
        change (H \ U).card = 9
        rw [card_sdiff_of_subset (filter_subset _ _),hH,h4]
      rw [card_erase_of_mem huX,hX9]
      obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) u
      omega
  have hB8 (x : Fin 67) (hx : x ∈ X) (hxu : x ≠ u) : bareDegree G x ≤ 8 := by
    have hxH := (mem_sdiff.mp hx).1
    have hx8 := (mem_sdiff.mp hx).2
    have hSub : H.filter (Bare G x) ⊆ ({u} : Finset (Fin 67)) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,fun hyU =>
        hNoMixed y hyH (mem_filter.mp hyU).2 x hxH (fun h => hx8 (mem_filter.mpr ⟨hxH,h⟩)) (hSymm hxy)⟩
      by_contra hn
      have hyu : y ≠ u := fun h => hn (mem_singleton.mpr h)
      have hux : Bare G u x := (mem_filter.mp (hRow ▸ mem_erase.mpr ⟨hxu,hx⟩)).2
      have huy : Bare G u y := (mem_filter.mp (hRow ▸ mem_erase.mpr ⟨hyu,hyX⟩)).2
      exact hux.2 ⟨y,huy.1.symm,hxy.1.symm⟩
    have hle := (card_le_card hSub).trans (show ({u} : Finset (Fin 67)).card ≤ 1 by simp)
    change bareContacts G H x ≤ 1 at hle
    obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) x
    have hn8 : spokes G H x ≠ 8 := fun h => hx8 (mem_filter.mpr ⟨hxH,h⟩)
    have hSp := hSpokes x hxH
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨haH,ha8⟩ := mem_filter.mp ha
  apply ThirteenHighThirteen.noP_near_holder_capacity_impossible hG hNo14 haH ha8
  intro I hI hn ht hr
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G a)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) a := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G a) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) a := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) a := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  have haJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)

  exfalso
  let S := J ∩ H
  let r := bareContacts G (J \ H) a
  let B := ∑ x ∈ J, bareDegree G x
  let e := if u ∈ J then 2 else 0
  have hIso := four_no_mixed_isolation hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hWidth
  change 16 ≤ J.card + r at hKeep
  have he4 (h : u ∈ J) : S.card ≤ 4 := by
    have hsub : S ⊆ insert u (U.erase a) := by
      intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxU : x ∈ U
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => haJ (he ▸ hxJ),hxU⟩)
      · have he : x = u := by
          by_contra hn
          have hxE : x ∈ X.erase u := mem_erase.mpr ⟨hn,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
          rw [←hRow] at hxE
          have hux := (mem_filter.mp hxE).2.1
          exact hJ h hxJ hux.ne hux
        exact mem_insert.mpr (Or.inl he)
    have hh := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_erase_of_mem ha,h4] at hh
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + if x = u then 2 else 0 := by
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    by_cases he : x = u
    · simp [he,hb]
    · rw [if_neg he,add_zero]
      by_cases hxU : x ∈ U
      · have hs : spokes G H x = 8 := (mem_filter.mp hxU).2
        have hNone : H.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
          hIso x hxH hs y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
        have hZero : bareContacts G H x = 0 := by
          change (H.filter (Bare G x)).card = 0
          rw [hNone,card_empty]
        obtain ⟨hc,hce⟩ := bare_row_cut (G := G) (H := H) x
        omega
      · exact hB8 x (mem_sdiff.mpr ⟨hxH,hxU⟩) he
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul] at hSum
  have heCap : ((S.filter fun x => x = u).card) * 2 ≤ e := by
    by_cases huJ : u ∈ J
    · have hsub : (S.filter fun x => x = u) ⊆ {u} :=
        fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
      have hCard := card_le_card hsub
      rw [card_singleton] at hCard
      simp only [e,if_pos huJ]
      omega
    · have hZero : S.filter (fun x => x = u) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => huJ ((mem_filter.mp hx).2 ▸ (mem_inter.mp (mem_filter.mp hx).1).1)
      simp [hZero,e,huJ]
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw : B ≤ 5 * J.card + 3 * S.card + e := by omega
  have he2 : e ≤ 2 := by dsimp [e]; split <;> omega
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ haJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    by_cases huJ : u ∈ J
    · have ht := he4 huJ
      omega
    · have he0 : e = 0 := if_neg huJ
      omega
  · obtain ⟨hUJ,_,_,_⟩ :=
      four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hJ h
    exact haJ (hUJ ha)

#print axioms four_isolated_no_ten_two
end Erdos151.Order67.FourMarkedRanks