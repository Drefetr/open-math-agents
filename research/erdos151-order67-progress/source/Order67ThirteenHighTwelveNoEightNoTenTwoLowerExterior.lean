import Order67ThirteenHighTwelveNoEightNoTenTwoLowerPair
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourASaturation

/-! Under the two-lower-grade profile, all other highs outside the unique (9,6) pair are A. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_two_lower_exterior
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hD2 : (H.filter (fun v => bareDegree G v ≤ 8)).card = 2) :
    let D := H.filter (fun v => bareDegree G v ≤ 8)
    let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
    ∃ p q, p ∈ H ∧ q ∈ H ∧ p ≠ q ∧
      bareDegree G p = 9 ∧ spokes G H p = 6 ∧ bareDegree G q = 9 ∧ spokes G H q = 6 ∧
      (∀ x ∈ D, Bare G x p ∧ Bare G x q) ∧ A = H \ insert p (insert q D) := by
  intro D A
  change D.card = 2 at hD2
  obtain ⟨p, q, hpH, hqH, hpq, hp9, hp6, hq9, hq6, hPair, ⟨d, hdD, hd8, hd6, hdRow⟩, hUnique⟩ :=
    rank_twelve_no_eight_no_ten_two_lower_unique_pair ctx hH hAlpha hSp hB haH ha9 ha7 hD2
  let C := insert p (insert q D)
  let R := H \ (C ∪ A)
  have hDH : D ⊆ H := filter_subset _ _
  have hAH : A ⊆ H := filter_subset _ _
  have hInfo (v : Fin 67) (hv : v ∈ R) : v ∈ H ∧ v ≠ p ∧ v ≠ q ∧ v ∉ D ∧ v ∉ A := by
    simpa [R, C] using hv
  have hTerm (v : Fin 67) (hv : v ∈ A) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
        (J ∩ H).card = 6 ∧ (bareRow G v ∩ H) ⊆ J ∧ 5 ≤ bareContacts G (J \ H) v ∧
        7 ≤ bareContacts G J v ∧
        ((J ∩ H) \ A) = {p, q} ∧ ((J ∩ H) ∩ A).card = 4 := by
    obtain ⟨hvH, hv9, hv7⟩ := mem_filter.mp hv
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal, hN2, hNType, hDN⟩ :=
      (rank_twelve_no_eight_no_ten_a_lower_grade_profile ctx hH hAlpha hSp hB hvH hv9 hv7).2 hD2.ge
    let X := J ∩ H
    let N := X.filter fun z => spokes G H z ≠ 7
    have hN2 : N.card = 2 := hN2
    have hNsub : N ⊆ {p, q} := fun x hx => by
      have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
      rcases hUnique x hxH (fun y hy => hDN y hy x hx) with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    have hNPair : N = {p, q} :=
      eq_of_subset_of_card_le hNsub (by simp [hpq, hN2])
    have hGrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x = 9 := by
      obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
      have hcap := hB x hxH
      by_contra! hn
      exact rank_twelve_no_eight_a_terminal_pure_no_low_grade ctx hvH hJ hLocal
        hJ11 hWidth hRet hTotal (fun z hz => hB z (mem_inter.mp hz).2) hxH hxJ (by omega)
    have hNA : X \ A = N := by
      ext x
      simp only [mem_sdiff, N, mem_filter, A]
      exact ⟨fun ⟨hx, hm⟩ => ⟨hx, fun hs => hm ⟨(mem_inter.mp hx).2, hGrade x hx, hs⟩⟩,
        fun ⟨hx, hn⟩ => ⟨hx, fun ⟨_, _, hs⟩ => hn hs⟩⟩
    have hCount := card_sdiff_add_card_inter X A
    rw [hNA, hN2, show X.card = 6 from hWidth] at hCount
    have hChosen4 : (X ∩ A).card = 4 := by omega
    exact ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal, hNA.trans hNPair, hChosen4⟩
  have hRNoA (r : Fin 67) (hr : r ∈ R) (v : Fin 67) (hv : v ∈ A) : ¬ Bare G r v := by
    intro hrv
    obtain ⟨hrH, hrp, hrq, _, hrA⟩ := hInfo r hr
    obtain ⟨J, _, _, _, _, hKeep, _, _, hPair, _⟩ := hTerm v hv
    have hrJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flipBare hrv⟩, hrH⟩)
    have hrPair : r ∈ ({p, q} : Finset _) := hPair ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hrJ, hrH⟩, hrA⟩
    exact (mem_insert.mp hrPair).elim hrp (fun h => hrq (mem_singleton.mp h))
  have hEdgeR (r : Fin 67) (hr : r ∈ R) : Bare G r p ∧ Bare G r q := by
    obtain ⟨hrH, hrp, hrq, _, hrA⟩ := hInfo r hr
    have haA : a ∈ A := mem_filter.mpr ⟨haH, ha9, ha7⟩
    obtain ⟨J, hJ, hLocal, hJ11, hWidth, _, hRet, hTotal, hPair, hA4⟩ := hTerm a haA
    have he : (J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) = (J ∩ H) ∩ A := by
      ext z
      simp only [A, mem_filter, mem_inter]
      tauto
    have hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := by
      rw [he, hA4]
    have hrJ : r ∉ J := fun h =>
      (mem_insert.mp (hPair ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h, hrH⟩, hrA⟩)).elim
        hrp (fun h => hrq (mem_singleton.mp h))
    have hra : r ≠ a := fun h => hrA (h ▸ haA)
    have hCols := (rank_twelve_no_eight_nine_seven_terminal_four_a_saturated ctx hH hAlpha hSp
      haH hJ hLocal hJ11 hWidth hRet hTotal hFour).2.2.2.2 r (mem_sdiff.mpr ⟨hrH, hrJ⟩) hra
    have hSub : (J ∩ H).filter (Bare G r) ⊆ {p, q} := by
      intro x hx
      obtain ⟨hxX, hrx⟩ := mem_filter.mp hx
      exact hPair ▸ mem_sdiff.mpr ⟨hxX, fun hxA => hRNoA r hr x hxA hrx⟩
    have hEq := eq_of_subset_of_card_le hSub (by
      have hc : ((J ∩ H).filter (Bare G r)).card = 2 := hCols
      simp [hpq, hc])
    have hpX : p ∈ (J ∩ H).filter (Bare G r) := hEq.symm ▸ mem_insert_self _ _
    have hqX : q ∈ (J ∩ H).filter (Bare G r) :=
      hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨(mem_filter.mp hpX).2, (mem_filter.mp hqX).2⟩
  refine ⟨p, q, hpH, hqH, hpq, hp9, hp6, hq9, hq6, hPair, ?_⟩
  -- The remaining contradiction is that any r in R forces both lower grades to have c=6.
  have hR0 : R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hrH, hrp, hrq, hrD, hrA⟩ := hInfo r hr
    have hDPlusR : insert r D ⊆ H.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with he | hx
      · subst x
        exact mem_filter.mpr ⟨hrH, flipBare (hEdgeR r hr).1⟩
      · exact mem_filter.mpr ⟨hDH hx, flipBare (hPair x hx).1⟩
    have hpCut := bare_row_cut (G := G) (H := H) p
    have hDPlusR3 : (insert r D).card = 3 := by rw [card_insert_of_notMem hrD, hD2]
    have hRow : H.filter (Bare G p) = insert r D := by
      apply (eq_of_subset_of_card_le hDPlusR _).symm
      rw [hDPlusR3]
      change bareContacts G H p ≤ 3
      omega
    have hOld : 2 ≤ ((bareRow G p ∩ H).filter (fun z => bareDegree G z ≤ 8)).card := by
      have hSub : D ⊆ (bareRow G p ∩ H).filter (fun z => bareDegree G z ≤ 8) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_inter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, flipBare (hPair x hx).1⟩, hDH hx⟩, (mem_filter.mp hx).2⟩
      exact hD2.symm.le.trans (card_le_card hSub)
    obtain ⟨J, hJ, _, hJ11, _, hKeep, hRet, _⟩ :=
      rank_twelve_no_eight_no_ten_nine_six_two_lower_successor ctx hH hAlpha hSp hB hpH hp9 hp6 hOld
    have hXD : insert r D ⊆ J ∩ H := by
      intro x hx
      have hxRow : x ∈ H.filter (Bare G p) := hRow.symm ▸ hx
      obtain ⟨hxH, hpx⟩ := mem_filter.mp hxRow
      exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpx⟩, hxH⟩), hxH⟩
    have hDef := rank_twelve_eleven_retaining_four_deficit_le_three ctx hH hAlpha hSp hpH hJ hJ11 hRet
    have hDefSum := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v) hXD
      (fun _ _ _ => Nat.zero_le _)
    have hC6 (x : Fin 67) (hx : x ∈ insert r D) : spokes G H x ≤ 6 := by
      rcases mem_insert.mp hx with he | hx
      · subst x
        have hr9 : bareDegree G r = 9 := by
          have hcap := hB r hrH
          by_contra! hn
          exact hrD (mem_filter.mpr ⟨hrH, by omega⟩)
        have hSpR := hSp r hrH
        by_contra! hn
        exact hrA (mem_filter.mpr ⟨hrH, hr9, by omega⟩)
      · have hPairSub : ({p, q} : Finset _) ⊆ H.filter (Bare G x) := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact mem_filter.mpr ⟨hpH, (hPair x hx).1⟩
          · cases mem_singleton.mp hy
            exact mem_filter.mpr ⟨hqH, (hPair x hx).2⟩
        have h2 := card_le_card hPairSub
        rw [card_insert_of_notMem (by simp [hpq]), card_singleton] at h2
        change 2 ≤ bareContacts G H x at h2
        have hx8 := (mem_filter.mp hx).2
        have hCut := bare_row_cut (G := G) (H := H) x
        omega
    have hAll6 : ∀ x ∈ insert r D, spokes G H x = 6 := by
      have hEach (x : Fin 67) (hx : x ∈ insert r D) : 1 ≤ 7 - spokes G H x := by
        have := hC6 x hx
        omega
      have hLower := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, mul_one, hDPlusR3] at hLower
      have hTight : (∑ _x ∈ insert r D, (1 : ℕ)) = ∑ x ∈ insert r D, (7 - spokes G H x) := by
        simp [hDPlusR3]
        omega
      have hPoint := (sum_eq_sum_iff_of_le hEach).mp hTight
      intro x hx
      have := hPoint x hx
      omega
    have hr9 : bareDegree G r = 9 := by
      have hcap := hB r hrH
      by_contra! hn
      exact hrD (mem_filter.mpr ⟨hrH, by omega⟩)
    have hDNo (x : Fin 67) (hx : x ∈ D) : ¬ Bare G r x := by
      intro hrx
      exact (hPair x hx).1.2 ⟨r, hrx.1, (hEdgeR r hr).1.1⟩
    have hSub : H.filter (Bare G r) ⊆ {p, q} := by
      intro x hx
      obtain ⟨hxH, hrx⟩ := mem_filter.mp hx
      by_contra h
      have hxD : x ∉ D := fun hxD => hDNo x hxD hrx
      have hxA : x ∉ A := fun hxA => hRNoA r hr x hxA hrx
      have hxR : x ∈ R := by
        refine mem_sdiff.mpr ⟨hxH, ?_⟩
        simp only [C, mem_union, mem_insert]
        simp only [mem_insert, mem_singleton, not_or] at h
        exact fun h' => h'.elim (fun h' => h'.elim h.1 (fun h' => h'.elim h.2 hxD)) hxA
      have hxp := (hEdgeR x hxR).1
      exact hrx.2 ⟨p, (hEdgeR r hr).1.1.symm, hxp.1.symm⟩
    have hCount := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hpq]), card_singleton] at hCount
    change bareContacts G H r ≤ 2 at hCount
    have hr6 := hAll6 r (mem_insert_self _ _)
    have hrCut := bare_row_cut (G := G) (H := H) r
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨hxH, hx9, hx7⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxC
    rcases mem_insert.mp hxC with rfl | hxC
    · omega
    rcases mem_insert.mp hxC with rfl | hxD
    · omega
    · have := (mem_filter.mp hxD).2
      omega
  · intro hx
    obtain ⟨hxH, hxC⟩ := mem_sdiff.mp hx
    by_contra hn
    have hxR : x ∈ R := mem_sdiff.mpr ⟨hxH, fun h => (mem_union.mp h).elim hxC hn⟩
    rw [hR0] at hxR
    exact notMem_empty x hxR

#print axioms rank_twelve_no_eight_no_ten_two_lower_exterior
end Erdos151.Order67
