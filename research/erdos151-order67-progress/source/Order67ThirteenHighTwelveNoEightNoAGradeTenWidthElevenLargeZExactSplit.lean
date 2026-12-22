import Order67ThirteenHighTwelveNoEightNoAGradeTenLargeZ

/-! Exact high-neighbor partition of all selected (8,7) vertices at width eleven. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
private theorem width_eleven_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzx, hzy⟩
  exact h.2 ⟨z, hzy, hzx⟩

open Classical in
theorem rank_twelve_no_eight_noA_width_eleven_four_spoke_large_z_exact_V_split
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card = 11) (hpH : p ∈ H)
    (hp10 : bareDegree G p = 10) (hc4 : spokes G H p = 4) :
    let X := I ∩ H
    let Y := H \ X
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    ∃ q ∈ Y.erase p,
      Z.card = bareContacts G Z p + bareContacts G Z q := by
  intro X Y Z
  have hYCard : Y.card = 2 := by
    have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
    rw [hWidth] at h
    simpa [Y, hH] using h
  have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
  have hpNotX : p ∉ X := by
    intro hpX
    have hSel := hBudget.2.2 (by simpa [X] using (show 9 ≤ (I ∩ H).card by omega)) p hpX
    omega
  have hpY : p ∈ Y := mem_sdiff.mpr ⟨hpH, hpNotX⟩
  have hErase : (Y.erase p).card = 1 := by simp [hpY, hYCard]
  obtain ⟨q, hqSet⟩ := Finset.card_eq_one.mp hErase
  have hqErase : q ∈ Y.erase p := by rw [hqSet]; simp
  have hqY : q ∈ Y := (mem_erase.mp hqErase).2
  have hOneY (v : Fin 67) (hv : v ∈ Z) : bareContacts G Y v = 1 := by
    have hvX : v ∈ X := (mem_filter.mp hv).1
    have hvI : v ∈ I := (mem_inter.mp hvX).1
    have hNoX : X.filter (Bare G v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxX := (mem_filter.mp hx).1
      have hxI := (mem_inter.mp hxX).1
      have hxBare := (mem_filter.mp hx).2
      exact hI hxI hvI hxBare.1.ne.symm hxBare.1.symm
    have hXContact : bareContacts G X v = 0 := by
      change (X.filter (Bare G v)).card = 0
      rw [hNoX]
      simp
    have hHContact : bareContacts G H v = 1 := by
      obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) v
      rw [hEq] at hCut
      have hvType := (mem_filter.mp hv).2
      omega
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) v
    rw [inter_eq_right.mpr (show X ⊆ H from inter_subset_right)] at hPart
    have hPart' : bareContacts G X v + bareContacts G Y v = bareContacts G H v := by
      simpa [Y, X, Nat.add_comm] using hPart
    rw [hXContact, hHContact] at hPart'
    omega
  have hNeighborSplit (v : Fin 67) (hv : v ∈ Z) : Bare G p v ∨ Bare G q v := by
    by_cases hpv : Bare G p v
    · exact Or.inl hpv
    · have hNcard : (Y.filter (Bare G v)).card = 1 := by
        change bareContacts G Y v = 1
        exact hOneY v hv
      have hNsub : Y.filter (Bare G v) ⊆ Y.erase p := by
        intro y hy
        have hyY := (mem_filter.mp hy).1
        have hyv := (mem_filter.mp hy).2
        have hyNe : y ≠ p := by
          intro heq
          subst y
          exact hpv (width_eleven_bare_symm hyv)
        exact mem_erase.mpr ⟨hyNe, hyY⟩
      have hNsubQ : Y.filter (Bare G v) ⊆ {q} := by
        intro y hy
        have hyErase : y ∈ Y.erase p := hNsub hy
        rw [hqSet] at hyErase
        exact hyErase
      have hNset : Y.filter (Bare G v) = {q} :=
        Finset.eq_of_subset_of_card_le hNsubQ (by rw [hNcard]; simp)
      have hqMem : q ∈ Y.filter (Bare G v) := by rw [hNset]; simp
      exact Or.inr (width_eleven_bare_symm (mem_filter.mp hqMem).2)
  let A := Z.filter (Bare G p)
  let B := Z.filter (Bare G q)
  have hCover : Z = A ∪ B := by
    ext v
    constructor
    · intro hv
      rcases hNeighborSplit v hv with hpv | hqv
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, hpv⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, hqv⟩)
    · intro hv
      rcases mem_union.mp hv with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
  have hDisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hpv hqv
    have hvZ : v ∈ Z := (mem_filter.mp hpv).1
    have hNcard : (Y.filter (Bare G v)).card = 1 := by
      change bareContacts G Y v = 1
      exact hOneY v hvZ
    have hpEdge : p ∈ Y.filter (Bare G v) := by
      apply mem_filter.mpr
      exact ⟨hpY, width_eleven_bare_symm (mem_filter.mp hpv).2⟩
    have hqEdge : q ∈ Y.filter (Bare G v) := by
      apply mem_filter.mpr
      exact ⟨hqY, width_eleven_bare_symm (mem_filter.mp hqv).2⟩
    have hpNeq : p ≠ q := by
      intro heq
      subst q
      exact (mem_erase.mp hqErase).1 rfl
    have hPair : ({p, q} : Finset (Fin 67)) ⊆ Y.filter (Bare G v) := by
      intro x hx
      rcases mem_insert.mp hx with hxP | hxQ
      · subst x; exact hpEdge
      · have hx' : x = q := mem_singleton.mp hxQ
        subst x; exact hqEdge
    have hCardPair : ({p, q} : Finset (Fin 67)).card = 2 := by simp [hpNeq]
    have hle := card_le_card hPair
    rw [hNcard] at hle
    omega
  have hCardSplit : Z.card = A.card + B.card := by
    rw [hCover, card_union_of_disjoint hDisj]
  have hPcontact : bareContacts G Z p = A.card := rfl
  have hQcontact : bareContacts G Z q = B.card := rfl
  have hCount : Z.card = bareContacts G Z p + bareContacts G Z q := by
    calc
      Z.card = A.card + B.card := hCardSplit
      _ = bareContacts G Z p + bareContacts G Z q := by rw [← hPcontact, ← hQcontact]
  exact ⟨q, hqErase, hCount⟩

end Erdos151.Order67

#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_eleven_four_spoke_large_z_exact_V_split
