import Order67ThirteenHighTwelveNoPTenMixedUniqueCenterLowRound4
import Order67ThirteenHighTwelveNoPTenMixedLowThreeLeavesRound4
/-! The other two discarded lows each meet three star leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_two_triple_lows_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun q => U.filter (Bare G q)
    let L := X.biUnion F
    let C := (lows H).filter (Bare G u)
    let Q := (X.erase p) ∪ (L \ F p)
    ∃ J : Finset (Fin 67), ∃ q ∈ X.erase p, ∃ r ∈ X.erase p, ∃ z ∈ C \ J,
      q ≠ r ∧ Q = insert q (F q) ∪ insert r (F r) ∧
      G.IsIndepSet J ∧ J.card = 12 ∧ J ∩ X = {p} ∧ (J ∩ U).card = 6 ∧
      (C \ J).card = 3 ∧ L \ F p ⊆ J ∩ U ∧
      (∀ y, y ∉ J → y ≠ u → bareContacts G J y ≤ 2) ∧
      Bare G q z ∧ Bare G r z ∧
      (((C \ J).erase z).card = 2) ∧
      (∀ l ∈ (C \ J).erase z, bareContacts G L l = 3) := by
  intro U X F L C Q
  obtain ⟨ J,q,hq,r,hr,z,hz,hqr,hQeq,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hSatLow,hSatHigh,hqz,hrz,hOthers⟩ :=
    rank_twelve_no_p_ten_mixed_unique_center_low_round4 ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  change Q = insert q (F q) ∪ insert r (F r) at hQeq
  let D := C \ J
  have hqX := mem_of_mem_erase hq
  have hrX := mem_of_mem_erase hr
  have hqp := (mem_erase.mp hq).1
  have hrp := (mem_erase.mp hr).1
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have huU : u ∈ U := mem_filter.mpr ⟨ huH,hu8⟩
  have huFp : u ∈ F p := mem_filter.mpr ⟨ huU,flipBare hup⟩
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  have huNotQ : u ∉ F q := fun h => Finset.disjoint_left.mp (hSix.2.2.2 p hpX q hqX (Ne.symm hqp)) huFp h
  have huNotR : u ∉ F r := fun h => Finset.disjoint_left.mp (hSix.2.2.2 p hpX r hrX (Ne.symm hrp)) huFp h
  have huL : u ∈ L := mem_biUnion.mpr ⟨ p,hpX,huFp⟩
  have hD2 : (D.erase z).card = 2 := by rw [card_erase_of_mem hz,hD3]
  have hTriple (l : Fin 67) (hl : l ∈ D.erase z) : bareContacts G L l = 3 := by
    have hlz := (mem_erase.mp hl).1
    have hlD := (mem_erase.mp hl).2
    have hlC := (mem_sdiff.mp hlD).1
    have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp hlC).1).2
    have hul := (mem_filter.mp hlC).2
    obtain ⟨ hnq,hnr⟩ := hOthers l hlD hlz
    have hnq' : ¬ Bare G l q := fun h => hnq (flipBare h)
    have hnr' : ¬ Bare G l r := fun h => hnr (flipBare h)
    let A := (F q ∪ F r).filter (Bare G l)
    have hQf : Q.filter (Bare G l) = A := by
      rw [hQeq]
      ext t
      by_cases htq : t = q
      · subst t; simp [A,hnq']
      by_cases htr : t = r
      · subst t; simp [A,hnr',htq]
      · simp [A,htq,htr]
    have hA2 : A.card = 2 := by
      have hh := hSatLow l hlD
      change (Q.filter (Bare G l)).card = 2 at hh
      rw [hQf] at hh
      exact hh
    have huA : u ∉ A := by
      intro huA
      rcases mem_union.mp (mem_filter.mp huA).1 with h | h
      · exact huNotQ h
      · exact huNotR h
    have hSub : insert u A ⊆ L.filter (Bare G l) := by
      intro t ht
      rcases mem_insert.mp ht with he | ht
      · subst t; exact mem_filter.mpr ⟨ huL,flipBare hul⟩
      · have htF := (mem_filter.mp ht).1
        have htBare := (mem_filter.mp ht).2
        rcases mem_union.mp htF with htq | htr
        · exact mem_filter.mpr ⟨ mem_biUnion.mpr ⟨ q,hqX,htq⟩,htBare⟩
        · exact mem_filter.mpr ⟨ mem_biUnion.mpr ⟨ r,hrX,htr⟩,htBare⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem huA,hA2] at hh
    change 3 ≤ bareContacts G L l at hh
    have hUpper := (rank_twelve_no_p_ten_mixed_low_three_leaves_round4 ctx hH hAlpha hP h10 l hlH).1
    change bareContacts G L l ≤ 3 at hUpper
    omega
  exact ⟨ J,q,hq,r,hr,z,hz,hqr,hQeq,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hqz,hrz,hD2,hTriple⟩
#print axioms rank_twelve_no_p_ten_mixed_two_triple_lows_round4
end Erdos151.Order67
