import Order67ThirteenHighTwelveNoPTenMixedTwoTripleLowsRound4
import Order67ThirteenHighTwelveNoPTenMixedTwoCentersOneLeafRound4
import Order67ThirteenHighTwelveNoPTenMixedHighMeetsDiscardedRound4
/-! A leaf's distinguished discarded low sees all selected matching highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_center_low_full_matching_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun q => U.filter (Bare G q)
    let L := X.biUnion F
    let M := U \ L
    let C := (lows H).filter (Bare G u)
    ∃ J : Finset (Fin 67), ∃ z ∈ C \ J,
      G.IsIndepSet J ∧ J.card = 12 ∧ J ∩ X = {p} ∧ (J ∩ U).card = 6 ∧
      (C \ J).card = 3 ∧ L \ F p ⊆ J ∩ U ∧
      (∀ y, y ∉ J → y ≠ u → bareContacts G J y ≤ 2) ∧
      (∀ w ∈ X.erase p, Bare G w z) ∧
      bareContacts G L z = 1 ∧
      (∀ y ∈ J ∩ M, Bare G y z) := by
  intro U X F L M C
  obtain ⟨J,q,hq,r,hr,z,hz,hqr,hQ,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hqz,hrz,hD2,hTriple⟩ :=
    rank_twelve_no_p_ten_mixed_two_triple_lows_round4 ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  have hpX : p ∈ X := mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hqX := mem_of_mem_erase hq
  have hrX := mem_of_mem_erase hr
  have hqp := (mem_erase.mp hq).1
  have hrp := (mem_erase.mp hr).1
  have hqH := (mem_sdiff.mp hqX).1
  have hrH := (mem_sdiff.mp hrX).1
  have hq8 : spokes G H q ≠ 8 := fun he => (mem_sdiff.mp hqX).2 (mem_filter.mpr ⟨hqH,he⟩)
  have hr8 : spokes G H r ≠ 8 := fun he => (mem_sdiff.mp hrX).2 (mem_filter.mpr ⟨hrH,he⟩)
  have hzC := (mem_sdiff.mp hz).1
  have hzH : z ∉ H := (mem_sdiff.mp (mem_filter.mp hzC).1).2
  have huz := (mem_filter.mp hzC).2
  have hz1 : bareContacts G L z = 1 :=
    rank_twelve_no_p_ten_mixed_two_centers_one_leaf_round4 ctx hH hAlpha hP h10
      hpH hp8 hqH hq8 hrH hr8 (Ne.symm hqp) (Ne.symm hrp) hqr huH hu8 hup hzH huz hqz hrz
  have hFpSub : F p ⊆ L := by
    intro t ht
    exact mem_biUnion.mpr ⟨p,hpX,ht⟩
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  have hX2 : (X.erase p).card = 2 := by
    have hh : X.card = 3 := hStruct.1
    rw [card_erase_of_mem hpX,hh]
  have hPairSub : ({q,r} : Finset (Fin 67)) ⊆ X.erase p := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hq
    · exact hr
  have hPairCard : ({q,r} : Finset (Fin 67)).card = 2 := by simp [hqr]
  have hPair : ({q,r} : Finset (Fin 67)) = X.erase p :=
    eq_of_subset_of_card_le hPairSub (by rw [hPairCard,hX2])
  have hOtherCenters : ∀ w ∈ X.erase p, Bare G w z := by
    intro w hw
    rw [← hPair] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hqz
    · exact hrz
  have hY (y : Fin 67) (hy : y ∈ J ∩ M) : Bare G y z := by
    have hyJ := (mem_inter.mp hy).1
    have hyM := (mem_inter.mp hy).2
    have hyU := (mem_sdiff.mp hyM).1
    have hyNotL := (mem_sdiff.mp hyM).2
    have hyH := (mem_filter.mp hyU).1
    have hpy : p ≠ y := by intro he; subst p; exact hp8 (mem_filter.mp hyU).2
    have hNoAdj : ¬ G.Adj p y := by
      intro h
      have hyBare := (hStruct.2.2 y hyU p hpH h.symm).1
      have hyL : y ∈ L := mem_biUnion.mpr ⟨p,hpX,mem_filter.mpr ⟨hyU,flipBare hyBare⟩⟩
      exact hyNotL hyL
    obtain ⟨l,hlD,hyl⟩ :=
      rank_twelve_no_p_ten_mixed_high_meets_discarded_round4 ctx hH hAlpha hP h10
        huH hu8 hpH hup hyH hpy hNoAdj hJ hNoEx (Or.inl hyJ)
    by_cases hlz : l = z
    · simpa [hlz] using hyl
    have hlErase : l ∈ (C \ J).erase z := mem_erase.mpr ⟨hlz,hlD⟩
    have hlC := (mem_sdiff.mp hlD).1
    have hlJ := (mem_sdiff.mp hlD).2
    have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp hlC).1).2
    have hlu : l ≠ u := fun he => hlH (he ▸ huH)
    have hl3 : bareContacts G L l = 3 := hTriple l hlErase
    have hFp1 : bareContacts G (F p) l = 1 :=
      (rank_twelve_no_p_ten_mixed_low_three_leaves_round4 ctx hH hAlpha hP h10 l hlH).2 hl3 p hpX
    let A := (L \ F p).filter (Bare G l)
    have hA2 : A.card = 2 := by
      have hSub : (F p).filter (Bare G l) ⊆ L.filter (Bare G l) :=
        filter_subset_filter _ hFpSub
      have hh := card_sdiff_add_card_inter (L.filter (Bare G l)) ((F p).filter (Bare G l))
      rw [inter_eq_right.mpr hSub] at hh
      have he : (L.filter (Bare G l)) \ ((F p).filter (Bare G l)) = A := by
        ext t
        simp only [A,mem_sdiff,mem_filter]
        tauto
      rw [he] at hh
      change A.card + bareContacts G (F p) l = bareContacts G L l at hh
      omega
    have hyNotA : y ∉ A := by
      intro hyA
      exact hyNotL (mem_sdiff.mp (mem_filter.mp hyA).1).1
    have hSub : insert y A ⊆ J.filter (Bare G l) := by
      intro t ht
      rcases mem_insert.mp ht with he | ht
      · subst t; exact mem_filter.mpr ⟨hyJ,flipBare hyl⟩
      · have htOther := (mem_filter.mp ht).1
        exact mem_filter.mpr ⟨(mem_inter.mp (hSel htOther)).1,(mem_filter.mp ht).2⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem hyNotA,hA2] at hh
    have hc := hNoEx l hlJ hlu
    change 3 ≤ bareContacts G J l at hh
    omega
  exact ⟨J,z,hz,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hOtherCenters,hz1,hY⟩
#print axioms rank_twelve_no_p_ten_mixed_center_low_full_matching_round4
end Erdos151.Order67
