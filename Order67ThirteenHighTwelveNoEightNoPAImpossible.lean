import Order67ThirteenHighTwelveNoEightNoPAASelectedEight

/-! The no-P-A-edge branch is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_no_p_a_edges_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ t ∈ H, bareDegree G t = 10 →
      ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G t x) : False := by
  let V := (bareRow G p ∩ H).filter (fun z => bareDegree G z = 8 ∧ spokes G H z = 7)
  have hV2 : 2 ≤ V.card := rank_twelve_no_eight_no_p_a_edges_p_has_two_leaves c hH hAlpha hSpokes
    hpH hp10 hvH hv9 hv7 hNo
  obtain ⟨x, hxV⟩ := card_pos.mp (by omega : 0 < V.card)
  have hNon : (V.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxV]; omega)
  obtain ⟨y, hyV⟩ := hNon
  have hyx : y ≠ x := (mem_erase.mp hyV).1
  have hyV' := (mem_erase.mp hyV).2
  have hLeaf : ∀ z ∈ V, z ∈ H ∧ bareDegree G z = 8 ∧ spokes G H z = 7 ∧
      Bare G p z ∧ bareRow G z ∩ H = {p} := by
    intro z hz
    have hzB := (mem_filter.mp hz).1
    have hzType := (mem_filter.mp hz).2
    have hzH := (mem_inter.mp hzB).2
    have hpz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzp : Bare G z p := ⟨hpz.1.symm, fun ⟨r, hzr, hpr⟩ => hpz.2 ⟨r, hpr, hzr⟩⟩
    have hpRow : p ∈ bareRow G z ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzp⟩, hpH⟩
    have hRow1 : (bareRow G z ∩ H).card = 1 := by
      have hc := (bare_row_cut (G := G) (H := H) z).1
      omega
    have he : bareRow G z ∩ H = {p} := by
      have hs : ({p} : Finset (Fin 67)) ⊆ bareRow G z ∩ H := by simp [hpRow]
      exact (eq_of_subset_of_card_le hs (by simp [hRow1])).symm
    exact ⟨hzH, hzType.1, hzType.2, hpz, he⟩
  have hx := hLeaf x hxV
  have hy := hLeaf y hyV'
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let T := J ∩ H
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hLeafOmit : ∀ z ∈ V, z ∉ J := by
    intro z hz hzJ
    have ht := hLeaf z hz
    have hpJ := rank_twelve_no_eight_no_p_a_edges_a_terminal_selected_eight_forces_p c hH hAlpha hSpokes
      hpH hp10 hvH hv9 hv7 hNo ht.1 ht.2.1 hzJ hJ hLocal hJ11 hWidth hRet hTotal
    exact (hJ hpJ hzJ ht.2.2.2.1.1.ne) ht.2.2.2.1.1
  have hxJ := hLeafOmit x hxV
  have hyJ := hLeafOmit y hyV'
  have hxv : x ≠ v := by intro he; subst x; omega
  have hyv : y ≠ v := by intro he; subst y; omega
  have hContactCap : ∀ z ∈ V, bareContacts G T z ≤ 1 := by
    intro z hz
    have ht := hLeaf z hz
    have hs : T.filter (Bare G z) ⊆ bareRow G z ∩ H := by
      intro q hq
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩, (mem_inter.mp (mem_filter.mp hq).1).2⟩
    have hc := card_le_card hs
    rw [ht.2.2.2.2] at hc
    simp only [card_singleton] at hc
    exact hc
  have hDef : spokeDeficit G H J = T.card + ∑ z ∈ T, (7 - spokes G H z) := by
    unfold spokeDeficit
    change (∑ z ∈ T, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ T, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hc := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨hvH, hvJ⟩)
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + T.card at hBudget
  rw [hDef, hJ11, hH] at hBudget
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({x,y} : Finset (Fin 67)))
    (t := (H \ J).erase v) (f := fun z => 2 - bareContacts G T z)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        . exact mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨hx.1, hxJ⟩⟩
        . exact mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨hy.1, hyJ⟩⟩)
    (by intros; omega)
  simp [Ne.symm hyx] at hPair
  change (2 - bareContacts G T x) + (2 - bareContacts G T y) ≤ markedShortage G H J v at hPair
  have hxCap := hContactCap x hxV
  have hyCap := hContactCap y hyV'
  have hDeltaZero : (∑ z ∈ T, (7 - spokes G H z)) = 0 := by omega
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hpJ : p ∉ J := by
    intro hpJ
    have hpTerm := single_le_sum (s := T) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hpJ, hpH⟩)
    omega
  have hZero : ∀ z ∈ V, bareContacts G T z = 0 := by
    intro z hz
    have ht := hLeaf z hz
    change (T.filter (Bare G z)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqT := (mem_filter.mp hq).1
    have hzq := (mem_filter.mp hq).2
    have hqRow : q ∈ bareRow G z ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzq⟩, (mem_inter.mp hqT).2⟩
    rw [ht.2.2.2.2] at hqRow
    have hqp : q = p := mem_singleton.mp hqRow
    exact hpJ (hqp ▸ (mem_inter.mp hqT).1)
  have hxZero := hZero x hxV
  have hyZero := hZero y hyV'
  omega

#print axioms rank_twelve_no_eight_no_p_a_edges_impossible
end Erdos151.Order67
