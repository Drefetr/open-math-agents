import Order67ThirteenHighTwelveSevenSpokeP3TwinCounts
import Order67ThirteenHighTwelveSevenSpokeP3TerminalLabels
import Order67ThirteenHighTwelveEightTenOneExteriorColumns

/-! If the two path ends have different mates, the terminal at the left end is impossible. -/
namespace Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

open Classical in
theorem distinct_endpoint_terminal_impossible (F : SevenTenP3Frame G H k)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {u v x y : Fin 67} (hCover : univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v)
    (hx : x ∈ twinResidual G H u v) (hy : y ∈ twinResidual G H u v) (hxy : x ≠ y)
    (hL : (H \ eightTenHighs G H).filter (Bare G (F.path 0)) = {x})
    (hR : (H \ eightTenHighs G H).filter (Bare G (F.path 2)) = {y})
    (hMax : 2 ≤ bareContacts G H x ∧ bareContacts G H x ≤ 4)
    (hUC : (sevenTenP3IsolateClass F u).card = 2)
    (hPair : 0 < bareContacts G (isolateExterior G H u) x) : False := by
  let P := eightTenHighs G H
  let I := univ.map F.isolates
  let a := F.path 0
  let m := F.path 1
  let b := F.path 2
  have hpH : P ⊆ H := filter_subset _ _
  have hma : Bare G a m := (F.path_adjacency 0 1 (by decide)).mpr (by decide)
  have hmb : Bare G m b := (F.path_adjacency 1 2 (by decide)).mpr (by decide)
  have hax : Bare G a x := (mem_filter.mp (hL.symm ▸ mem_singleton_self x)).2
  have hxX : x ∈ H \ P := (mem_sdiff.mp hx).1
  have hyX : y ∈ H \ P := (mem_sdiff.mp hy).1
  have hRight : H.filter (Bare G b) = {m,y} := F.endpoint_row (Or.inr rfl) hR
  obtain ⟨haH,ha8,ha10⟩ := mem_filter.mp (F.path_family 0)
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha haH ha10 ha8
  let S := J ∩ H
  let T := J ∩ P
  have hKeepHigh {z : Fin 67} (hz : z ∈ H) (haz : Bare G a z) : z ∈ J :=
    hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,haz⟩,hz⟩)
  have hmJ := hKeepHigh (hpH (F.path_family 1)) hma
  have hxJ := hKeepHigh (mem_sdiff.mp hxX).1 hax
  have hmT : m ∈ T := mem_inter.mpr ⟨hmJ,F.path_family 1⟩
  have hSx : x ∈ S := mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩
  have haJ : a ∉ J := fun h => hJ h hmJ hma.1.ne hma.1
  have hbJ : b ∉ J := fun h => hJ hmJ h hmb.1.ne hmb.1
  have hmI : m ∉ I := fun h => Finset.disjoint_left.mp F.disjoint (mem_map.mpr ⟨1,mem_univ _,rfl⟩) h
  have hNoQ (w : Fin 67) (hw : w ∈ H) : bareDegree G w = 11 → spokes G H w ≠ 7 :=
    rank_twelve_seven_eleven_impossible ctx hH hAlpha hw
  obtain ⟨hT4,_,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ haH hJ hJ12 hJ6 hRet.ge hTot
  have hTSub : T ⊆ S := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hpH (mem_inter.mp h).2⟩
  have hxT : x ∉ T := fun h => (mem_sdiff.mp hxX).2 (mem_inter.mp h).2
  have hInsert : insert x T ⊆ S := insert_subset hSx hTSub
  have hUpper := card_le_card hInsert
  rw [card_insert_of_notMem hxT,show S.card = 6 from hJ6] at hUpper
  have hCases : T.card = 4 ∨ T.card = 5 := by change 4 ≤ T.card at hT4; omega
  have hxLab := rank_twelve_eight_ten_exterior_anchor_degree_two_to_four ctx hH hAlpha haH
    (mem_sdiff.mpr ⟨hSx,(mem_sdiff.mp hxX).2⟩) hJ hJ12 hJ6 hRet.ge hTot hMax.1 hMax.2
  have hSupport : T ⊆ insert m I := by
    intro z hz
    obtain ⟨hzJ,hzP⟩ := mem_inter.mp hz
    change z ∈ eightTenHighs G H at hzP
    rcases mem_union.mp (F.exhaustive ▸ hzP) with hzPath | hzI
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hzPath
      fin_cases i
      · exact (haJ hzJ).elim
      · exact mem_insert_self _ _
      · exact (hbJ hzJ).elim
    · exact mem_insert_of_mem hzI
  have hOmitB : b ∈ H \ J := mem_sdiff.mpr ⟨hpH (F.path_family 2),hbJ⟩
  have hBNeeds (hCol : bareContacts G S b = 2) : y ∈ J := by
    by_contra hn
    have hSub : S.filter (Bare G b) ⊆ {m} := by
      intro z hz
      obtain ⟨hzS,hbz⟩ := mem_filter.mp hz
      have h := hRight ▸ (show z ∈ H.filter (Bare G b) from mem_filter.mpr ⟨(mem_inter.mp hzS).2,hbz⟩)
      rw [mem_insert,mem_singleton] at h
      exact mem_singleton.mpr (h.resolve_right (fun he => hn (he ▸ (mem_inter.mp hzS).1)))
    have h := card_le_card hSub
    change (S.filter (Bare G b)).card = 2 at hCol
    rw [hCol,card_singleton] at h
    omega
  rcases hCases with hFour | hFive
  · exact False.elim (by
      have hCols := rank_twelve_eight_ten_two_exterior_columns ctx hH hAlpha (F.path_family 0)
        hJ hJ12 hJ6 hFour hRet.ge hTot
      have hyJ := hBNeeds (hCols b hOmitB)
      have hyS : y ∈ S := mem_inter.mpr ⟨hyJ,(mem_sdiff.mp hyX).1⟩
      have hyNo : y ∉ insert x T := by
        rw [mem_insert,not_or]
        exact ⟨hxy.symm,fun h => (mem_sdiff.mp hyX).2 (mem_inter.mp h).2⟩
      have hEq : insert y (insert x T) = S := by
        apply eq_of_subset_of_card_le (insert_subset hyS hInsert)
        rw [card_insert_of_notMem hyNo,card_insert_of_notMem hxT,hFour,show S.card = 6 from hJ6]
      have ho : ∃ z ∈ I, z ∉ J := by
        by_contra! h
        have hSub : insert m I ⊆ T := insert_subset hmT (fun z hz => mem_inter.mpr ⟨h z hz,F.isolates_subset hz⟩)
        have hCard := card_le_card hSub
        rw [card_insert_of_notMem hmI,show I.card = 4 from F.isolates_card,hFour] at hCard
        omega
      obtain ⟨z,hzI,hzJ⟩ := ho
      have hNo : ∀ t ∈ S, ¬ Bare G z t := by
        intro t ht hzt
        have ht' := hEq.symm ▸ ht
        rw [mem_insert,mem_insert] at ht'
        rcases ht' with rfl | rfl | ht'
        · exact F.twin_residual_misses_isolates hCover hy z hzI (flipBare hzt)
        · exact F.twin_residual_misses_isolates hCover hx z hzI (flipBare hzt)
        · have hP := F.isolate_zero hzI
          have hPos : 0 < bareContacts G P z := card_pos.mpr ⟨t,mem_filter.mpr ⟨(mem_inter.mp ht').2,hzt⟩⟩
          exact (Nat.ne_of_gt hPos hP).elim
      have hCol := hCols z (mem_sdiff.mpr ⟨hpH (F.isolates_subset hzI),hzJ⟩)
      change bareContacts G S z = 2 at hCol
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (S.filter (Bare G z)).card from by change 0 < bareContacts G S z; omega)
      exact hNo t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  · have hEq : S = insert x T := (eq_of_subset_of_card_le hInsert (by
      rw [card_insert_of_notMem hxT,hFive,show S.card = 6 from hJ6])).symm
    have hEqT : T = insert m I := eq_of_subset_of_card_le hSupport (by
      rw [card_insert_of_notMem hmI,show I.card = 4 from F.isolates_card,hFive])
    have hyJ : y ∉ J := fun h => by
      have hyS : y ∈ S := mem_inter.mpr ⟨h,(mem_sdiff.mp hyX).1⟩
      exact (mem_insert.mp (hEq ▸ hyS)).elim hxy.symm (fun h => (mem_sdiff.mp hyX).2 (mem_inter.mp h).2)
    obtain ⟨hOff,hCols⟩ := rank_twelve_eight_ten_one_exterior_columns ctx hH hAlpha (F.path_family 0)
      (mem_sdiff.mp hxX).2 hJ hJ12 hJ6 hFive hEq hxLab.1 hTot
    rcases hxLab.2 with hSix | _
    · exact hyJ (hBNeeds (hCols hSix b hOmitB))
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((isolateExterior G H u).filter (Bare G x)).card from hPair)
      obtain ⟨hzQ,hxz⟩ := mem_filter.mp hz
      have hU : sevenTenP3IsolateClass F u ⊆ I := filter_subset _ _
      have hBare : insert x (sevenTenP3IsolateClass F u) ⊆ J.filter (Bare G z) := by
        apply insert_subset (mem_filter.mpr ⟨hxJ,flipBare hxz⟩)
        intro t ht
        have htI := hU ht
        have htT : t ∈ T := hEqT.symm ▸ mem_insert_of_mem htI
        have hRt : isolateExterior G H t = isolateExterior G H u := (mem_filter.mp ht).2
        exact mem_filter.mpr ⟨(mem_inter.mp htT).1,flipBare (mem_filter.mp (hRt.symm ▸ hzQ)).2⟩
      have hxNot : x ∉ sevenTenP3IsolateClass F u := fun h => (mem_sdiff.mp hxX).2 (F.isolates_subset (hU h))
      have hC := card_le_card hBare
      rw [card_insert_of_notMem hxNot,hUC] at hC
      have hzX := SixIsolateProbe.pair_outside u hzQ
      have hzA : z ≠ a := fun h => (mem_sdiff.mp hzX).2 (h.symm ▸ F.path_family 0)
      have hCap := hOff z hzA
      change _ ≤ bareContacts G J z at hC
      omega

#print axioms distinct_endpoint_terminal_impossible
end Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame
