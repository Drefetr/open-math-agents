import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence
import Order67ThirteenHighTwelveThreeMarksNineSevenPure
import Order67ThirteenHighTwelveCommonBarePairs
import Order67ThirteenHighTwelveThreeMarkedPairSum
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! Mark domination forces a ten-vertex low reservoir at the regular root maximum. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_all_nine_seven_root_twelve_low_reservoir
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    ∃ e : Endpoint G H (ManyHigh.bareRow G x), e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧
      12 ≤ ((lows H).filter fun l => bareContacts G (e.J ∩ H) l = 0).card := by
  obtain ⟨e,_,hn,hw,hk,_,_,_,_,hCharge⟩ :=
    three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
  let S := e.J ∩ H
  let M := e.J ∩ e.marks
  let V := S \ M
  let L := lows H
  have hMsub : M ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_filter.mp (mem_inter.mp hz).2).1⟩
  have hMcard : M.card = 3 := hk
  have hScard : S.card = 8 := hw
  have hVcard : V.card = 5 := by
    change (S \ M).card = 5
    rw [card_sdiff_of_subset hMsub,hScard,hMcard]
  have hLcard : L.card = 54 := by
    change ((univ : Finset (Fin 67)) \ H).card = 54
    rw [card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have hCommon (m : Fin 67) (hmM : m ∈ M) (v : Fin 67) (hvV : v ∈ V) :
      ∃ l ∈ L, Bare G m l ∧ Bare G v l := by
    have hmM' := (mem_inter.mp hmM).2
    have hmH := (mem_filter.mp hmM').1
    have hm8 := (mem_filter.mp hmM').2
    have hvS := (mem_sdiff.mp hvV).1
    have hvH := (mem_inter.mp hvS).2
    have hvM := (mem_sdiff.mp hvV).2
    have hv8 : spokes G H v ≠ 8 := fun hv8 => hvM (mem_inter.mpr ⟨(mem_inter.mp hvS).1,mem_filter.mpr ⟨hvH,hv8⟩⟩)
    have hvPure := three_marks_all_nine_seven_unmarked_pure ctx hH hAlpha h hm hRows hvH hv8
    obtain ⟨l,hl,hml,hvl⟩ := (h.1 m hmH hm8).2 v hvH
    exact ⟨l,hl,hml,hvPure l hvl⟩
  have hCross := common_bare_pairs_cross_incidence M V L hMcard hVcard hCommon
  have hMrow (m : Fin 67) (hmM : m ∈ M) : (L.filter (Bare G m)).card = 8 := by
    change spokes G H m = 8
    exact (mem_filter.mp (mem_inter.mp hmM).2).2
  have hMcommon (m : Fin 67) (hmM : m ∈ M) (n : Fin 67) (hnM : n ∈ M) (_ : m ≠ n) :
      ∃ l ∈ L, Bare G m l ∧ Bare G n l := by
    have hmMark := (mem_inter.mp hmM).2
    have hnMark := (mem_inter.mp hnM).2
    have hmH := (mem_filter.mp hmMark).1
    have hm8 := (mem_filter.mp hmMark).2
    have hnH := (mem_filter.mp hnMark).1
    have hn8 := (mem_filter.mp hnMark).2
    obtain ⟨l,hl,hml,hnl⟩ := (h.1 m hmH hm8).2 n hnH
    have hlLow : l ∉ H := (mem_sdiff.mp hl).2
    exact ⟨l,hl,hml,rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hn8 hlLow hnl⟩
  have hSelfCross := three_mark_rows_self_cross_incidence M L hMcard hMrow hMcommon
  have hMarkTotal : (∑ l ∈ L, bareContacts G M l) = 24 := by
    rw [sum_bareContacts_comm L M]
    calc
      _ = ∑ _m ∈ M, (8 : ℕ) := sum_congr rfl (by intro m hmM; exact hMrow m hmM)
      _ = 24 := by simp [hMcard]
  have hSsub : S ⊆ e.J := inter_subset_left
  have hCap (l : Fin 67) (hl : l ∈ L) : bareContacts G S l ≤ 3 := by
    by_cases hlJ : l ∈ e.J
    · have hZero : S.filter (Bare G l) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hzS := (mem_filter.mp hz).1
        have hlz := (mem_filter.mp hz).2
        exact e.independent hlJ (hSsub hzS) hlz.1.ne hlz.1
      change (S.filter (Bare G l)).card ≤ 3
      rw [hZero,card_empty]
      decide
    · have hEx := single_le_sum (s := lows H \ e.J) (f := fun z => bareContacts G e.J z - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hl,hlJ⟩)
      change bareContacts G e.J l - 2 ≤ e.lowExcess at hEx
      have hSub : bareContacts G S l ≤ bareContacts G e.J l :=
        card_le_card (filter_subset_filter _ hSsub)
      omega
  have hPoint (l : Fin 67) (hl : l ∈ L) :
      bareContacts G M l * bareContacts G V l ≤ bareContacts G S l - 1 := by
    have hPart := bareContacts_partition (G := G) (I := S) (H := M) l
    rw [inter_eq_right.mpr hMsub] at hPart
    change bareContacts G V l + bareContacts G M l = bareContacts G S l at hPart
    have hC := hCap l hl
    have hA : bareContacts G M l ≤ 3 := by omega
    interval_cases ha : bareContacts G M l <;> simp [ha] <;> omega
  have hProd := sum_le_sum hPoint
  have hSquare (l : Fin 67) (hl : l ∈ L) :
      bareContacts G M l * bareContacts G M l =
        bareContacts G M l * (bareContacts G M l - 1) + bareContacts G M l := by
    have hSub : bareContacts G M l ≤ bareContacts G S l :=
      card_le_card (filter_subset_filter _ hMsub)
    have hA : bareContacts G M l ≤ 3 := by have hh := hCap l hl; omega
    interval_cases ha : bareContacts G M l <;> simp [ha]
  have hSquareSum : (∑ l ∈ L, bareContacts G M l * bareContacts G M l) =
      (∑ l ∈ L, bareContacts G M l * (bareContacts G M l - 1)) + 24 := by
    calc
      _ = ∑ l ∈ L, (bareContacts G M l * (bareContacts G M l - 1) + bareContacts G M l) :=
        sum_congr rfl hSquare
      _ = _ := by rw [sum_add_distrib,hMarkTotal]
  have hSelfMinus : 6 ≤ ∑ l ∈ L, bareContacts G M l * (bareContacts G M l - 1) := by omega
  have hZeroIn (l : Fin 67) (hlL : l ∈ L) (hlJ : l ∈ e.J) : bareContacts G S l = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzS := (mem_filter.mp hz).1
    have hlz := (mem_filter.mp hz).2
    exact e.independent hlJ (hSsub hzS) hlz.1.ne hlz.1
  have hExEq : (∑ l ∈ L, (bareContacts G S l - 2)) =
      ∑ l ∈ L \ e.J, (bareContacts G S l - 2) := by
    symm
    apply sum_subset sdiff_subset
    intro l hlL hlNot
    have hlJ : l ∈ e.J := by
      by_contra hlJ
      exact hlNot (mem_sdiff.mpr ⟨hlL,hlJ⟩)
    rw [hZeroIn l hlL hlJ]
    simp
  have hExTotal : (∑ l ∈ L, (bareContacts G S l - 2)) ≤ e.lowExcess := by
    rw [hExEq]
    have hh := sum_le_sum (s := L \ e.J) (fun l hl =>
      Nat.sub_le_sub_right (card_le_card (filter_subset_filter (Bare G l) hSsub)) 2)
    change (∑ l ∈ L \ e.J, (bareContacts G S l - 2)) ≤ e.lowExcess at hh
    exact hh
  have hPointStrong (l : Fin 67) (hl : l ∈ L) :
      2 * (bareContacts G M l * bareContacts G V l) +
        bareContacts G M l * (bareContacts G M l - 1) ≤
      2 * (bareContacts G S l - 1) + 2 * (bareContacts G S l - 2) := by
    have hPart := bareContacts_partition (G := G) (I := S) (H := M) l
    rw [inter_eq_right.mpr hMsub] at hPart
    change bareContacts G V l + bareContacts G M l = bareContacts G S l at hPart
    have hC := hCap l hl
    have hA : bareContacts G M l ≤ 3 := by omega
    interval_cases ha : bareContacts G M l <;> simp [ha] <;> omega
  have hStrongSum := sum_le_sum hPointStrong
  have hStrong :
      2 * (∑ l ∈ L, bareContacts G M l * bareContacts G V l) +
        (∑ l ∈ L, bareContacts G M l * (bareContacts G M l - 1)) ≤
      2 * (∑ l ∈ L, (bareContacts G S l - 1)) +
        2 * (∑ l ∈ L, (bareContacts G S l - 2)) := by
    simpa only [sum_add_distrib, ← mul_sum] using hStrongSum
  have hDup : 17 ≤ ∑ l ∈ L, (bareContacts G S l - 1) := by omega
  have hMarkSum : (∑ z ∈ S, if z ∈ M then 1 else 0) = M.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hMsub,sum_const,smul_eq_mul,mul_one]
  have hSpEach (z : Fin 67) (hzS : z ∈ S) :
      spokes G H z = 7 + (if z ∈ M then 1 else 0) := by
    have hzH := (mem_inter.mp hzS).2
    by_cases hzM : z ∈ M
    · have hz8 := (mem_filter.mp (mem_inter.mp hzM).2).2
      simp [hzM,hz8]
    · have hz8 : spokes G H z ≠ 8 := fun hz8 =>
        hzM (mem_inter.mpr ⟨(mem_inter.mp hzS).1,mem_filter.mpr ⟨hzH,hz8⟩⟩)
      have hz7 := (hRows z hzH hz8).2
      simp [hzM,hz7]
  have hSpSum : (∑ z ∈ S, spokes G H z) = 59 := by
    rw [sum_congr rfl hSpEach,sum_add_distrib,sum_const,smul_eq_mul,hMarkSum,hScard,hMcard]
  have hTotal : (∑ l ∈ L, bareContacts G S l) = 59 := by
    rw [sum_bareContacts_comm L S]
    change (∑ z ∈ S, spokes G H z) = 59
    exact hSpSum
  let N := L.filter fun l => bareContacts G S l ≠ 0
  let D := L.filter fun l => bareContacts G S l = 0
  have hSplitEach (l : Fin 67) (_ : l ∈ L) :
      bareContacts G S l = (if bareContacts G S l ≠ 0 then 1 else 0) +
        (bareContacts G S l - 1) := by
    by_cases hc : bareContacts G S l = 0 <;> simp [hc] <;> omega
  have hSplitSum : (∑ l ∈ L, bareContacts G S l) =
      N.card + ∑ l ∈ L, (bareContacts G S l - 1) := by
    rw [sum_congr rfl hSplitEach,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hPart := card_filter_add_card_filter_not (s := L) (p := fun l => bareContacts G S l = 0)
  change D.card + N.card = L.card at hPart
  refine ⟨e,hn,hw,hk,?_⟩
  change 12 ≤ D.card
  omega

#print axioms three_marks_all_nine_seven_root_twelve_low_reservoir
end Erdos151.Order67.AfterIsolation
