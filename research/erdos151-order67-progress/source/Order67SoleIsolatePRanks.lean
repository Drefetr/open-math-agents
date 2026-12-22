import Order67SoleIsolatePAppendGraph

/-! Arithmetic bounds for ordinary terminals at a five-spoke grade ten
with a sole isolated mark and no six- or seven-spoke grade ten. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Here m counts enlargements, w is selected high width, p counts retained
old highs, z counts the selected isolate, q counts selected grade tens, and
g is their grade sum. The budgets give the centered cut families used in
the degree-five search. -/
theorem sole_isolate_five_spoke_ten_terminal_arithmetic
    {m w p z q g d s : Nat}
    (hm : m ≤ 2) (hp : p ≤ 5) (hw : w ≤ p + 2 * m)
    (hz : z ≤ 1) (hNewMark : z ≤ 2 * m)
    (hGrade : g + 2 * z ≤ 10 * w) (hTens : g + z ≤ 9 * w + q)
    (hDeficit : w + 2 * q ≤ d + z) (hShortage : 2 * (1 - z) ≤ s)
    (hRaw : (if m = 0 then 63 else if m = 1 then 74 else 84) +
      (10 - m - 2) ≤ 5 * (10 + m - w) + g)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) +
      (10 - m - p) + d + s ≤ 5 * (10 + m) + 28 + w) :
    (m = 0 ∧ p = 5 ∧ w = 5 ∧ z = 0 ∧ 46 ≤ g) ∨
    (m = 1 ∧ p = 5 ∧
      ((w = 6 ∧ z = 1 ∧ q = 3 ∧ g = 56 ∧ d = 11 ∧ s = 0) ∨ w = 7)) ∨
    (m = 2 ∧ z = 1 ∧ ((w = 8 ∧ 4 ≤ p) ∨ (w = 9 ∧ p = 5))) := by
  have hMoves : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hMoves with rfl | rfl | rfl
  · simp at hRaw
    exact Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩
  · simp at hRaw hMarked
    have hWidth : w = 6 ∨ w = 7 := by omega
    rcases hWidth with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, by omega, Or.inl ⟨rfl, by omega, by omega, by omega,
        by omega, by omega⟩⟩)
    · exact Or.inr (Or.inl ⟨rfl, by omega, Or.inr rfl⟩)
  · simp at hRaw hMarked
    have hOne : z = 1 := by omega
    have hWidth : w = 8 ∨ w = 9 := by omega
    rcases hWidth with rfl | rfl
    · exact Or.inr (Or.inr ⟨rfl, hOne, Or.inl ⟨rfl, by omega⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl, hOne, Or.inr ⟨rfl, by omega⟩⟩)

open Classical in
/-- The degree-five rank alternatives apply to an ordinary enlargement
terminal starting from the bare ten of a five-spoke grade ten. -/
theorem sole_isolate_five_spoke_ten_terminal_ranks
    {I K H : Finset (Fin n)} {x j : Fin n} {m : Nat}
    (hH : H.card = 14) (hx : x ∈ H) (hj : j ∈ H) (hxj : x ≠ j)
    (hI : I.card = 10) (hInitialHigh : (I ∩ H).card = 5)
    (hOld : ∀ v ∈ I, Bare G x v)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12)
    (hJGrade : bareDegree G j = 8) (hIso : bareContacts G H j = 0)
    (hHigh : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hNonmark : ∀ v ∈ H, v ≠ j → bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hFloor : let pack := ∑ v ∈ univ \ K, min (bareContacts G K v) 2
      (K.card = 10 → 63 ≤ pack) ∧ (K.card = 11 → 74 ≤ pack) ∧
        (K.card = 12 → 84 ≤ pack)) :
    let S := K ∩ H
    let w := S.card
    let p := ((I ∩ H) ∩ K).card
    let z : Nat := if j ∈ S then 1 else 0
    let q := (S.filter fun v => bareDegree G v = 10).card
    let g := ∑ v ∈ S, bareDegree G v
    let d := ∑ v ∈ S, (8 - bareContacts G (univ \ H) v)
    let s := ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v)
    (m = 0 ∧ p = 5 ∧ w = 5 ∧ z = 0 ∧ 46 ≤ g) ∨
    (m = 1 ∧ p = 5 ∧
      ((w = 6 ∧ z = 1 ∧ q = 3 ∧ g = 56 ∧ d = 11 ∧ s = 0) ∨ w = 7)) ∨
    (m = 2 ∧ z = 1 ∧ ((w = 8 ∧ 4 ≤ p) ∨ (w = 9 ∧ p = 5))) := by
  dsimp only
  let S := K ∩ H
  let F := if m = 0 then 63 else if m = 1 then 74 else 84
  have hSize := (enlargement_chain_bounds hChain.toEnlargementChain).1
  rw [hI] at hSize
  have hm : m ≤ 2 := by omega
  have hF : F ≤ ∑ v ∈ univ \ K, min (bareContacts G K v) 2 := by
    obtain ⟨h10, h11, h12⟩ := hFloor
    have hPlaces : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hPlaces with rfl | rfl | rfl
    · exact h10 (by omega)
    · exact h11 (by omega)
    · exact h12 (by omega)
  have hJSpoke : bareContacts G (univ \ H) j = 8 := by
    have hParts := bareContacts_partition (G := G) (I := univ) (H := H) j
    rw [univ_inter, hIso, add_zero] at hParts
    exact hParts.trans hJGrade
  have hSpokes (v : Fin n) (hv : v ∈ H) : bareContacts G (univ \ H) v ≤ 8 := by
    by_cases hvj : v = j
    · simp [hvj, hJSpoke]
    · exact (hNonmark v hv hvj).trans (by decide)
  obtain ⟨_, _, _, hWidth, hRaw, hMarked⟩ := terminal_high_row_budgets hx hH
    (by omega : m < I.card) hOld hInd hChain hLow hSpokes hF
  have hP : ((I ∩ H) ∩ K).card ≤ 5 := by
    calc
      _ ≤ (I ∩ H).card := card_le_card inter_subset_left
      _ = _ := hInitialHigh
  have hLowCard : (K \ H).card = 10 + m - S.card := by
    have hCards := card_inter_add_card_sdiff K H
    change S.card + (K \ H).card = K.card at hCards
    omega
  have hJOut : j ∉ I := by
    intro hjI
    have hEdge := hOld j hjI
    have hReverse : Bare G j x :=
      ⟨hEdge.1.symm, fun ⟨v, hvx, hvj⟩ => hEdge.2 ⟨v, hvj, hvx⟩⟩
    have hPos : 0 < bareContacts G H j :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hReverse⟩⟩
    omega
  have hZ : (if j ∈ S then 1 else 0) ≤ (1 : Nat) := by split <;> decide
  have hNewMark : (if j ∈ S then 1 else 0) ≤ 2 * m := by
    by_cases hJS : j ∈ S
    · have hNew : j ∈ K \ I := mem_sdiff.mpr ⟨(mem_inter.mp hJS).1, hJOut⟩
      have hPos : 1 ≤ (K \ I).card := card_pos.mpr ⟨j, hNew⟩
      simpa [hJS] using hPos.trans (enlargement_chain_bounds hChain.toEnlargementChain).2.2
    · simp [hJS]
  have hShort : 2 * (1 - (if j ∈ S then 1 else 0)) ≤
      ∑ v ∈ (H \ S).erase x, (2 - bareContacts G S v) := by
    by_cases hJS : j ∈ S
    · simp [hJS]
    · have hOmit : j ∈ (H \ S).erase x := mem_erase.mpr ⟨hxj.symm, mem_sdiff.mpr ⟨hj, hJS⟩⟩
      have hCross : bareContacts G S j ≤ bareContacts G H j :=
        card_le_card (filter_subset_filter (Bare G j) inter_subset_right)
      have hZero : bareContacts G S j = 0 := by omega
      have hByJ := single_le_sum (f := fun v => 2 - bareContacts G S v)
        (fun _ _ => Nat.zero_le _) hOmit
      simpa [hJS, hZero] using hByJ
  obtain ⟨hGrade, hTens, hDeficit⟩ :=
    sole_isolate_selected_noTD_budgets (S := S) inter_subset_right hJGrade hJSpoke
      hHigh hNonmark hNoTD
  have hRaw' := (Nat.le_add_right _ _).trans hRaw
  rw [hI, hLowCard] at hRaw'
  rw [hI, hSize] at hMarked
  exact sole_isolate_five_spoke_ten_terminal_arithmetic hm hP hWidth hZ hNewMark
    hGrade hTens hDeficit hShort hRaw' hMarked

end Erdos151.Order67
