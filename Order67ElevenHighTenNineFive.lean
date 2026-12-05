import Order67ElevenHighTenRetainedDegree
import Order67EightHighNineGrades

/-! Exclude five spokes at bare grade nine by ordinary and bare contact accounting. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_grade_nine_spokes_ne_five_of_low_degree_bounds (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hOrdNine : ∀ v ∈ H, bareDegree G v = 9 → G.degree v ≤ 11)
    (hPureNine : ∀ v ∈ H, bareDegree G v = 9 → 3 ≤ spokes G H v →
      ∀ w, G.Adj v w → Bare G v w)
    (hLowNine : ∀ v ∈ H, bareDegree G v = 9 →
      ordinaryContacts G (lows H) v ≤ 5 ∧
        (spokes G H v ≠ 5 → ordinaryContacts G (lows H) v ≤ 4))
    (hLowEight : ∀ v ∈ H, bareDegree G v = 8 →
      ordinaryContacts G (lows H) v ≤ 8 ∧
        (ordinaryContacts G (lows H) v = 8 → spokes G H v = 6 ∧ G.degree v ≤ 10))
    (hLowOther : ∀ v ∈ H, bareDegree G v ≤ 8 → ordinaryContacts G (lows H) v ≤ 11)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) : spokes G H u ≠ 5 := by
  intro hu5
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  let L := B \ H
  have hB9 : B.card = 9 := hu9
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hL5 : L.card = 5 := by
    have hEq : L = (lows H).filter (Bare G u) := by ext v; simp [L, B, lows]; tauto
    rw [hEq]
    exact hu5
  have hPart : L.card + S.card = B.card := card_sdiff_add_card_inter B H
  have hS4 : S.card = 4 := by omega
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hI10 : I.card = 10 := hStep.size.trans (by omega)
    have hChain : EnlargementChain B I 1 := .step hStep.size hStep.lost (.refl I)
    obtain ⟨huI, _⟩ := retained_center_contact hOld hI hChain (by omega)
    have hRetain := enlargement_chain_retains_lows hChain (show S ⊆ B from inter_subset_left)
      (show L ⊆ B from sdiff_subset) (by
        exact disjoint_left.mpr fun _ hs hl => (mem_sdiff.mp hl).2 (mem_inter.mp hs).2)
    have hContact : (L ∩ I).card ≤ bareContacts G (I \ H) u := by
      apply card_le_card
      intro v hv
      obtain ⟨hvL, hvI⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp hvL).2⟩,
        hOld v (mem_sdiff.mp hvL).1⟩
    obtain ⟨hFour, hSat⟩ := c.ten_retained_rows hAlpha hSpokes hGrade hNoSix hI hI10
      (mem_sdiff.mpr ⟨hu, huI⟩)
    have hZero : (S \ I).card = 0 := by omega
    have hSI : S ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
    have hNo := (hSat (by omega)).2
    have hHas : S ⊆ (I ∩ H).filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨mem_inter.mpr ⟨hSI hv, (mem_inter.mp hv).2⟩, hOld v (mem_inter.mp hv).1⟩
    have h := card_le_card hHas
    change S.card ≤ bareContacts G (I ∩ H) u at h
    omega
  let Q := S.filter fun v => bareDegree G v = 9
  let P := Q.filter fun v => 3 ≤ spokes G H v
  let ell := fun v => ordinaryContacts G (lows H) v
  have hPS : P ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  have hPure (v : Fin 67) (hv : v ∈ P) : ∀ w, G.Adj v w → Bare G v w := by
    obtain ⟨hvQ, hv3⟩ := mem_filter.mp hv
    obtain ⟨hvS, hv9⟩ := mem_filter.mp hvQ
    exact hPureNine v (mem_inter.mp hvS).2 hv9 hv3
  have hPrivate := ordinary_private_budget_of_local c.fourFree hLocal
    (hPS.trans inter_subset_left) hPure
  have hRetained : 5 ≤ (L.filter (G.Adj u)).card := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1), hL5]
  have hOrdLow := ordinary_low_contacts_lower_bound hB hLocal.1
    (fun v _ => c.degree v) hu huB hRetained hPrivate
  change 2 * 67 + 15 * S.card + P.card + 5 ≤
    (∑ v ∈ S, ell v) + 17 * B.card + 2 * H.card at hOrdLow
  have hEleven := c.eleven
  have hQFilter : S.filter (fun v => bareDegree G v = 9) = Q := rfl
  have hPFilter : S.filter (fun v => v ∈ P) = P := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun hv => hPS hv))
  have hPerLow (k : Nat) (hk : 4 ≤ k) (hOther : ∀ v ∈ S, bareDegree G v ≠ 9 → ell v ≤ k)
      (v : Fin 67) (hv : v ∈ S) :
      ell v + (if bareDegree G v = 9 then k - 4 else 0) ≤ k + if v ∈ P then 1 else 0 := by
    by_cases hv9 : bareDegree G v = 9
    · have h : ell v ≤ 5 ∧ (spokes G H v ≠ 5 → ell v ≤ 4) :=
        hLowNine v (mem_inter.mp hv).2 hv9
      by_cases hp : v ∈ P
      · simp only [hv9, hp, if_true]
        omega
      · have hC : spokes G H v ≠ 5 := fun hv5 =>
          hp (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, hv9⟩, by omega⟩)
        have := h.2 hC
        simp only [hv9, hp, if_true, if_false, add_zero]
        omega
    · have h := hOther v hv hv9
      simp only [hv9, if_false, add_zero]
      omega
  have hLoose := sum_le_sum (s := S)
    (hPerLow 11 (by decide) fun v hv hv9 => hLowOther v (mem_inter.mp hv).2
      (by have := hGrade v (mem_inter.mp hv).2; omega))
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hQFilter, hPFilter] at hLoose
  have hLooseSum : (∑ v ∈ S, ell v) + 7 * Q.card ≤ 11 * S.card + P.card := by
    simpa [Nat.mul_comm] using hLoose
  have hQ2Upper : Q.card ≤ 2 := by omega
  have hBarePer (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v ≤ 8 + if bareDegree G v = 9 then 1 else 0 := by
    have := hGrade v (mem_inter.mp hv).2
    split <;> omega
  have hBareSum := sum_le_sum (s := S) hBarePer
  rw [sum_add_distrib, ← sum_filter, hQFilter] at hBareSum
  have hBareHigh : (∑ v ∈ S, bareDegree G v) ≤ 8 * S.card + Q.card := by
    simpa [Nat.mul_comm] using hBareSum
  have hBare := bareDegree_sum_eq_effective_add_excess hB
  let E := ∑ v ∈ univ \ B, (bareContacts G B v - 2)
  change (∑ v ∈ B, bareDegree G v) = effective G B + E at hBare
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ B from inter_subset_left)
  rw [show B \ S = L from sdiff_inter_self_left B H] at hRawSplit
  have hLow := c.low_raw_cap (J := L)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hFloor := c.local_rank_floor hB hLocal (by omega) (by omega)
  simp [rankFloor, hB9] at hFloor
  have hCenter : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hB9]
  have hExtra : bareContacts G B u - 2 ≤ E := single_le_sum
    (s := univ \ B) (f := fun v => bareContacts G B v - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
  have hQ2 : Q.card = 2 := by omega
  have hE7 : E = 7 := by omega
  have hTightBare : ∀ v ∈ S, bareDegree G v = 8 + if bareDegree G v = 9 then 1 else 0 := by
    apply (sum_eq_sum_iff_of_le hBarePer).mp
    rw [sum_add_distrib, ← sum_filter, hQFilter]
    simp only [sum_const, smul_eq_mul, mul_one]
    omega
  have hOther8 (v : Fin 67) (hv : v ∈ S) (hv9 : bareDegree G v ≠ 9) : bareDegree G v = 8 := by
    simpa [hv9] using hTightBare v hv
  have hTightLow : ∀ v ∈ S,
      ell v + (if bareDegree G v = 9 then 4 else 0) ≤ 8 + if v ∈ P then 1 else 0 := by
    simpa using hPerLow 8 (by decide)
      (fun v hv hv9 => (hLowEight v (mem_inter.mp hv).2 (hOther8 v hv hv9)).1)
  have hLowEq : ∀ v ∈ S,
      ell v + (if bareDegree G v = 9 then 4 else 0) = 8 + if v ∈ P then 1 else 0 := by
    apply (sum_eq_sum_iff_of_le hTightLow).mp
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hQFilter, hPFilter]
    simp only [sum_const, smul_eq_mul, mul_one]
    have hBound := sum_le_sum (s := S) hTightLow
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hQFilter, hPFilter] at hBound
    simp only [sum_const, smul_eq_mul, mul_one] at hBound
    omega
  have hOtherType (v : Fin 67) (hv : v ∈ S) (hv9 : bareDegree G v ≠ 9) :
      spokes G H v = 6 ∧ G.degree v ≤ 10 := by
    have hvP : v ∉ P := fun hp => hv9 (mem_filter.mp (mem_filter.mp hp).1).2
    have hEq := hLowEq v hv
    simp only [hvP, hv9, if_false, add_zero] at hEq
    exact (hLowEight v (mem_inter.mp hv).2 (hOther8 v hv hv9)).2 hEq
  have hDeficitEach (v : Fin 67) (hv : v ∈ S) :
      (2 + (if bareDegree G v ≠ 9 then 1 else 0) + if v ∈ P then 2 else 0) ≤
        13 - G.degree v := by
    by_cases hv9 : bareDegree G v = 9
    · have hDeg := hOrdNine v (mem_inter.mp hv).2 hv9
      by_cases hp : v ∈ P
      · have hEq := pure_vertex_degree_eq_bare_degree (hPure v hp)
        simp [hp, hv9, hEq]
      · simp [hp, hv9]
        omega
    · have hvP : v ∉ P := fun hp => hv9 (mem_filter.mp (mem_filter.mp hp).1).2
      have hDeg := (hOtherType v hv hv9).2
      simp [hvP, hv9]
      omega
  have hDef := sum_le_sum (s := S) hDeficitEach
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hPFilter] at hDef
  have hRemain : (S.filter (fun v => bareDegree G v ≠ 9)).card = 2 := by
    have hEq : S.filter (fun v => bareDegree G v ≠ 9) = S \ Q := by
      ext v
      simp only [Q, mem_sdiff, mem_filter]
      tauto
    rw [hEq, card_sdiff_of_subset (filter_subset _ _), hS4, hQ2]
  simp only [sum_const, smul_eq_mul, mul_one] at hDef
  rw [hRemain, hS4] at hDef
  have hFullDef := sum_le_sum_of_subset_of_nonneg (f := fun v => 13 - G.degree v)
    (show S ⊆ B from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
  have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hB hLocal
    (hPS.trans inter_subset_left) hPure (fun v _ => c.degree v)
  change 2 * 67 + (∑ v ∈ B, (13 - G.degree v)) + P.card + E ≤ 17 * B.card at hOrd
  have hP0 : P.card = 0 := by omega
  let O := H \ B
  have hO7 : O.card = 7 := by
    have h := c.high_partition B
    change O.card + S.card = 11 at h
    omega
  have hSaturate (v : Fin 67) (hv : v ∈ Q) : H.filter (Bare G v) = O := by
    obtain ⟨hvS, hv9⟩ := mem_filter.mp hv
    have hSmall : spokes G H v ≤ 2 := by
      by_contra! h
      have hPos : 0 < P.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩
      omega
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hSub : H.filter (Bare G v) ⊆ O := by
      intro x hx
      obtain ⟨hxH, hvx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxH, fun hxB => hB (mem_inter.mp hvS).1 hxB hvx.1.ne hvx.1⟩
    apply eq_of_subset_of_card_le hSub
    change O.card ≤ bareContacts G H v
    omega
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < (S \ Q).card by
    rw [card_sdiff_of_subset (filter_subset _ _), hS4, hQ2]
    decide)
  obtain ⟨hrS, hrQ⟩ := mem_sdiff.mp hr
  have hr9 : bareDegree G r ≠ 9 := fun h => hrQ (mem_filter.mpr ⟨hrS, h⟩)
  have hr8 := hOther8 r hrS hr9
  have hr6 := (hOtherType r hrS hr9).1
  have hrSplit := bare_grade_spoke_split (G := G) (H := H) r
  have hur := hOld r (mem_inter.mp hrS).1
  have huR : u ∈ H.filter (Bare G r) := mem_filter.mpr
    ⟨hu, ⟨hur.1.symm, fun ⟨z, hzr, hzu⟩ => hur.2 ⟨z, hzu, hzr⟩⟩⟩
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((H.filter (Bare G r)).erase u).card by
    rw [card_erase_of_mem huR]
    change 0 < bareContacts G H r - 1
    omega)
  obtain ⟨hwu, hwBare⟩ := mem_erase.mp hw
  obtain ⟨hwH, hrw⟩ := mem_filter.mp hwBare
  have hwB : w ∉ B := fun h => hB (mem_inter.mp hrS).1 h hrw.1.ne hrw.1
  have hSub : insert r Q ⊆ B.filter (Bare G w) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hvQ
    · exact mem_filter.mpr ⟨(mem_inter.mp hrS).1,
        ⟨hrw.1.symm, fun ⟨z, hzw, hzr⟩ => hrw.2 ⟨z, hzr, hzw⟩⟩⟩
    · have hwv := (mem_filter.mp (show w ∈ H.filter (Bare G v) from
        (hSaturate v hvQ).symm ▸ mem_sdiff.mpr ⟨hwH, hwB⟩)).2
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hvQ).1).1,
        ⟨hwv.1.symm, fun ⟨z, hzw, hzv⟩ => hwv.2 ⟨z, hzv, hzw⟩⟩⟩
  have hHits := card_le_card hSub
  rw [card_insert_of_notMem hrQ, hQ2] at hHits
  change 3 ≤ bareContacts G B w at hHits
  have hCap := bareContacts_le_two_of_concentrated_excess huB hwB hwu
    (by rw [hCenter]; exact hE7)
  omega

#print axioms Context.ten_grade_nine_spokes_ne_five_of_low_degree_bounds

end Erdos151.Order67.ElevenHighThirteen
