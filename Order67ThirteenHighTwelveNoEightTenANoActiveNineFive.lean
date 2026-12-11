import Order67ThirteenHighTwelveNoEightDeficientTwoTerminalZeroShortage

/-! At ten A with unique P, no (9,5) high can meet an A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_no_active_nine_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr9 : bareDegree G r = 9) (hr5 : spokes G H r = 5)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hvr : Bare G v r) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let U := H \ A
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrNotA : r ∉ A := by intro h; have := (mem_filter.mp h).2.2; omega
  have hpr : p ≠ r := by intro he; subst p; omega
  have hpOut : p ∈ U := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hrOut : r ∈ U := mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hA10' : A.card = 10 := hA10
  have hU3 : U.card = 3 := by
    change (H \ A).card = 3
    rw [card_sdiff_of_subset (show A ⊆ H from filter_subset _ _), hH, hA10']
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let T := J ∩ H
  have hrJ : r ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvr⟩, hrH⟩)
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hpJ : p ∉ J := by
    intro hpJ
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,r} : Finset (Fin 67))) (t := T)
      (f := fun z => 7 - spokes G H z)
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
          . exact mem_inter.mpr ⟨hpJ, hpH⟩
          . exact mem_inter.mpr ⟨hrJ, hrH⟩)
      (by intros; omega)
    simp [hpr, hp5, hr5] at hPair
    change (∑ z ∈ T, (7 - spokes G H z)) ≤ 2 at hDelta
    omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hOther : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxp : x ≠ p := fun he => hpJ (he ▸ (mem_inter.mp hx).1)
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
    by_contra hn
    have hx10 : bareDegree G x = 10 := by omega
    have he := rank_twelve_no_eight_ten_a_unique_grade_ten c hH hAlpha hSpokes hA10 hpH hp10 hxH hx10 hvH hv9 hv7
    exact hxp he.symm
  have hHigh := sum_le_sum hOther
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hvU : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _, hvJ⟩
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hvU
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  have hAllEx : (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 5 := by omega
  have hv7total : bareContacts G J v = 7 := by omega
  have hpv : p ≠ v := by intro he; subst p; omega
  have hpU : p ∈ (univ \ J).erase v := mem_erase.mpr ⟨hpv, mem_sdiff.mpr ⟨mem_univ _, hpJ⟩⟩
  have hSplit := sum_erase_add (univ \ J) (fun x => bareContacts G J x - 2) hvU
  have hpEx := single_le_sum (s := (univ \ J).erase v) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hpU
  have hpCap : bareContacts G J p ≤ 2 := by omega
  have hShort := rank_twelve_no_eight_deficient_two_terminal_zero_shortage c hH hAlpha hSpokes
    hrH (by omega) hvH hv9 hv7 hvr hJ hLocal hJ11 hWidth hKeep hRet
  have hHighA : ∀ x ∈ A \ J, 2 ≤ bareContacts G T x := by
    intro x hx
    have hxA := (mem_sdiff.mp hx).1
    have hxH := (mem_filter.mp hxA).1
    have hxJ := (mem_sdiff.mp hx).2
    by_cases hxv : x = v
    . subst x
      have hc := (bare_row_cut (G := G) (H := H) v).1
      have hSub : bareRow G v ∩ H ⊆ T.filter (Bare G v) := by
        intro z hz
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeep hz, (mem_inter.mp hz).2⟩, (mem_filter.mp (mem_inter.mp hz).1).2⟩
      have hcard := card_le_card hSub
      change _ ≤ bareContacts G T v at hcard
      omega
    . exact hShort.2 x (mem_sdiff.mpr ⟨hxH, hxJ⟩) hxv
  have hNoOmittedA : ∀ x ∈ A \ J, ¬ Bare G p x := by
    intro x hx hpx
    have hxA := (mem_sdiff.mp hx).1
    have hxJ := (mem_sdiff.mp hx).2
    have hxType := (mem_filter.mp hxA).2
    have hxp : Bare G x p := ⟨hpx.1.symm, fun ⟨z, hxz, hpz⟩ => hpx.2 ⟨z, hpz, hxz⟩⟩
    have hpNot : p ∉ T.filter (Bare G x) := by intro hp; exact hpJ (mem_inter.mp (mem_filter.mp hp).1).1
    have hs : insert p (T.filter (Bare G x)) ⊆ bareRow G x ∩ H := by
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | hz
      . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxp⟩, hpH⟩
      . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, (mem_inter.mp (mem_filter.mp hz).1).2⟩
    have hc := card_le_card hs
    rw [card_insert_of_notMem hpNot] at hc
    have hxHigh := hHighA x hx
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    change bareContacts G T x + 1 ≤ _ at hc
    omega
  let O := ((bareRow G p ∩ H) \ J)
  have hOsub : O ⊆ (U.erase p).erase r := by
    intro x hx
    have hxRow := (mem_sdiff.mp hx).1
    have hxJ := (mem_sdiff.mp hx).2
    have hxH := (mem_inter.mp hxRow).2
    have hpx := (mem_filter.mp (mem_inter.mp hxRow).1).2
    have hxA : x ∉ A := fun hxA => (hNoOmittedA x (mem_sdiff.mpr ⟨hxA, hxJ⟩)) hpx
    have hxp : x ≠ p := hpx.1.ne.symm
    have hxr : x ≠ r := fun he => hxJ (he ▸ hrJ)
    exact mem_erase.mpr ⟨hxr, mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩⟩
  have hrErase : r ∈ U.erase p := mem_erase.mpr ⟨Ne.symm hpr, hrOut⟩
  have hOutside1 : ((U.erase p).erase r).card = 1 := by rw [card_erase_of_mem hrErase, card_erase_of_mem hpOut, hU3]
  have hOcap := card_le_card hOsub
  have hProw5 : (bareRow G p ∩ H).card = 5 := by have hc := (bare_row_cut (G := G) (H := H) p).1; omega
  have hRowParts := card_sdiff_add_card_inter (bareRow G p ∩ H) J
  have hSelectedSub : (bareRow G p ∩ H) ∩ J ⊆ J.filter (Bare G p) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp (mem_inter.mp hx).1).1).2⟩
  have hSelected := card_le_card hSelectedSub
  change _ ≤ bareContacts G J p at hSelected
  change O.card + _ = (bareRow G p ∩ H).card at hRowParts
  omega

#print axioms rank_twelve_no_eight_ten_a_no_active_nine_five
end Erdos151.Order67
