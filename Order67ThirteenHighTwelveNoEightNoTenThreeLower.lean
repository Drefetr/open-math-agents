import Order67ThirteenHighTwelveNoEightNoTenThreeLowerBlock
import Order67ThirteenHighTwelveNoEightNoTenALowOwnership
import Order67ThirteenHighThirteenQEmpty

/-! At rank twelve, a (9,7) high and the grade-nine cap exclude three lower grades. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (exclusiveLows)
open ThirteenHighThirteen (exclusiveLowSet mem_exclusiveLowSet sum_exclusiveLows_le_exclusiveLowSet)
open RankTwelveCrossing (flipBare neighbor_mem_of_full_contacts)

open Classical in
theorem rank_twelve_no_eight_no_ten_three_lower_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hD3 : (H.filter (fun v => bareDegree G v ≤ 8)).card = 3) : False := by
  let D := H.filter (fun v => bareDegree G v ≤ 8)
  let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  have hD3 : D.card = 3 := hD3
  have hD2 : 2 ≤ D.card := by omega
  have hDH : D ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := filter_subset _ _
  have hTFull (p : Fin 67) (hp9 : bareDegree G p = 9) (hp6 : spokes G H p = 6)
      (hpD : ∀ w ∈ D, Bare G p w) : H.filter (Bare G p) = D := by
    have h := (bare_row_cut (G := G) (H := H) p)
    have hC : (H.filter (Bare G p)).card = 3 := by
      change bareContacts G H p = 3
      omega
    exact (eq_of_subset_of_card_le (fun w hw => mem_filter.mpr ⟨hDH hw, hpD w hw⟩)
      (by omega : (H.filter (Bare G p)).card ≤ D.card)).symm
  have hAClosed (x : Fin 67) (hx : x ∈ A) (y : Fin 67) (hyH : y ∈ H) (hxy : Bare G x y) : y ∈ A := by
    obtain ⟨hxH, hx9, hx7⟩ := mem_filter.mp hx
    obtain ⟨I, hI, hLocal, hI11, hWidth, hKeep, hRet, hTotal, hN2, hNType, hDN⟩ :=
      (rank_twelve_no_eight_no_ten_a_lower_grade_profile ctx hH hAlpha hSp hB hxH hx9 hx7).2 hD2
    have hyI := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, hyH⟩)
    have hyX : y ∈ I ∩ H := mem_inter.mpr ⟨hyI, hyH⟩
    have hy9 : bareDegree G y = 9 :=
      rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB hxH hx9 hx7 hyH hxy
    refine mem_filter.mpr ⟨hyH, hy9, ?_⟩
    by_contra hn
    have hyN : y ∈ (I ∩ H).filter (fun v => spokes G H v ≠ 7) := mem_filter.mpr ⟨hyX, hn⟩
    have hRow := hTFull y hy9 (hNType y hyN).2 (fun z hz => flipBare (hDN z hz y hyN))
    have hxD : x ∈ D := hRow ▸ mem_filter.mpr ⟨hxH, flipBare hxy⟩
    have := (mem_filter.mp hxD).2
    omega
  obtain ⟨I, _, _, _, _, _, _, _, hN2, hNType, hDN⟩ :=
    (rank_twelve_no_eight_no_ten_a_lower_grade_profile ctx hH hAlpha hSp hB haH ha9 ha7).2 hD2
  let N := (I ∩ H).filter (fun v => spokes G H v ≠ 7)
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp (show 1 < N.card from by
    change N.card = 2 at hN2
    omega)
  obtain ⟨hp9, hp6⟩ := hNType p hp
  obtain ⟨hq9, hq6⟩ := hNType q hq
  have hpH := (mem_inter.mp (mem_filter.mp hp).1).2
  have hqH := (mem_inter.mp (mem_filter.mp hq).1).2
  have hpD (v : Fin 67) (hv : v ∈ D) : Bare G p v := flipBare (hDN v hv p hp)
  have hqD (v : Fin 67) (hv : v ∈ D) : Bare G q v := flipBare (hDN v hv q hq)
  obtain ⟨hDPoint, hpEx, J, hJ, hWidth, hDX, hXType, hCols⟩ :=
    rank_twelve_no_eight_no_ten_three_lower_block ctx hH hAlpha hSp hB
      hpH hp9 hp6 hqH hpq rfl hD3 hpD hqD
  have hqEx := (rank_twelve_no_eight_no_ten_three_lower_block ctx hH hAlpha hSp hB
    hqH hq9 hq6 hpH hpq.symm rfl hD3 hqD hpD).2.1
  let C := insert p (insert q D)
  let R := H \ C
  have hpNotD : p ∉ D := fun h => by have := (mem_filter.mp h).2; omega
  have hqNotD : q ∉ D := fun h => by have := (mem_filter.mp h).2; omega
  have hpNotA : p ∉ A := fun h => by have := (mem_filter.mp h).2.2; omega
  have hqNotA : q ∉ A := fun h => by have := (mem_filter.mp h).2.2; omega
  have hCH : C ⊆ H := insert_subset hpH (insert_subset hqH hDH)
  have hR8 : R.card = 8 := by
    change (H \ C).card = 8
    rw [card_sdiff_of_subset hCH, hH]
    dsimp only [C]
    rw [card_insert_of_notMem (by simp [hpq, hpNotD]), card_insert_of_notMem hqNotD, hD3]
  have hRA : R = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxH, hxC⟩ := mem_sdiff.mp hx
      have hxD : x ∉ D := fun h => hxC (mem_insert_of_mem (mem_insert_of_mem h))
      by_cases hxJ : x ∈ J
      · exact mem_filter.mpr ⟨hxH, hXType x (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hxH⟩, hxD⟩)⟩
      have hxp : x ≠ p := fun he => hxC (he ▸ mem_insert_self _ _)
      have h2 := hCols x (mem_sdiff.mpr ⟨hxH, hxJ⟩) hxp
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G x)).card by
        change 0 < bareContacts G (J ∩ H) x
        omega)
      obtain ⟨hyX, hxy⟩ := mem_filter.mp hy
      have hyD : y ∉ D := by
        intro hyD
        have hyType := hDPoint y hyD
        have hRow := bare_row_cut (G := G) (H := H) y
        have hPair : bareContacts G ({p, q} : Finset _) y = 2 := by
          unfold bareContacts
          rw [filter_eq_self.mpr (fun v hv => (mem_insert.mp hv).elim
            (fun he => he.symm ▸ flipBare (hpD y hyD))
            (fun he => (mem_singleton.mp he).symm ▸ flipBare (hqD y hyD))),
            card_insert_of_notMem (by simpa using hpq), card_singleton]
        have hxPair := neighbor_mem_of_full_contacts (insert_subset hpH (singleton_subset_iff.mpr hqH))
          (show bareContacts G H y ≤ bareContacts G ({p, q} : Finset _) y by omega) hxH (flipBare hxy)
        exact hxC ((mem_insert.mp hxPair).elim (fun he => he ▸ mem_insert_self _ _)
          (fun he => (mem_singleton.mp he) ▸ mem_insert_of_mem (mem_insert_self _ _)))
      exact hAClosed y (mem_filter.mpr ⟨(mem_inter.mp hyX).2, hXType y (mem_sdiff.mpr ⟨hyX, hyD⟩)⟩)
        x hxH (flipBare hxy)
    · intro hx
      refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1, ?_⟩
      intro hxC
      rcases mem_insert.mp hxC with rfl | hxC
      · exact hpNotA hx
      rcases mem_insert.mp hxC with rfl | hxD
      · exact hqNotA hx
      · have := (mem_filter.mp hxD).2
        have := (mem_filter.mp hx).2.1
        omega
  have hA8 : A.card = 8 := hRA ▸ hR8
  let F := lows H
  let E := insert p (insert q A)
  have hE : E ⊆ H := insert_subset hpH (insert_subset hqH hAH)
  have hSumEx : 48 ≤ ∑ v ∈ E, (exclusiveLows G H v).card := by
    have hSumA : 40 ≤ ∑ v ∈ A, (exclusiveLows G H v).card := by
      have h := sum_le_sum (s := A) (f := fun _ => (5 : ℕ))
        (g := fun v => (exclusiveLows G H v).card) (fun v hv => by
          obtain ⟨hvH, hv9, hv7⟩ := mem_filter.mp hv
          exact rank_twelve_no_eight_no_ten_a_five_exclusive_of_two_lower ctx hH hAlpha hSp hB
            hvH hv9 hv7 hD2)
      simpa [hA8] using h
    dsimp only [E]
    rw [sum_insert (by simp [hpq, hpNotA]), sum_insert hqNotA]
    omega
  have hOnly : exclusiveLowSet G H E ⊆ F.filter (fun l => bareContacts G H l = 1) := by
    intro l hl
    obtain ⟨hlL, u, huE, hul, hUniq⟩ := mem_exclusiveLowSet.mp hl
    have he : H.filter (Bare G l) = {u} := by
      ext v
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hvH, hlv⟩ => hUniq v hvH (flipBare hlv),
        fun he => he.symm ▸ ⟨hE huE, flipBare hul⟩⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hlL⟩, ?_⟩
    change (H.filter (Bare G l)).card = 1
    rw [he, card_singleton]
  have hExCap := (sum_exclusiveLows_le_exclusiveLowSet hE).trans (card_le_card hOnly)
  have hSpokes (v : Fin 67) (hv : v ∈ H) : 6 + (if v ∈ A then 1 else 0) ≤ spokes G H v := by
    by_cases ha : v ∈ A
    · simp [ha, (mem_filter.mp ha).2.2]
    · have hC : v ∈ C := by
        by_contra h
        exact ha (hRA ▸ mem_sdiff.mpr ⟨hv, h⟩)
      simp only [ha, if_false, add_zero]
      rcases mem_insert.mp hC with rfl | hC
      · exact hp6.ge
      rcases mem_insert.mp hC with rfl | hC
      · exact hq6.ge
      · exact (hDPoint v hC).2.ge
  have hSpTotal := sum_le_sum hSpokes
  rw [sum_add_distrib, sum_const, smul_eq_mul, hH, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr hAH, sum_const, smul_eq_mul, mul_one, hA8] at hSpTotal
  have hL54 : F.card = 54 := by change (univ \ H).card = 54; simp [card_sdiff, hH]
  have hCap := sum_bareContacts_add_four_mul_exclusive_le (G := G) H F
    (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
  change (∑ v ∈ H, spokes G H v) + _ ≤ 5 * F.card at hCap
  omega

#print axioms rank_twelve_no_eight_no_ten_three_lower_impossible
end Erdos151.Order67
