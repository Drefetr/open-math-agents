import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponents

/-! A balanced regular component on four vertices has complete crossing rows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem regular_four_component_row
    {G : SimpleGraph (Fin 67)} {P S C : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) (hS : S.card = 6)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C)
    (hC4 : C.card = 4) {v : Fin 67} (hv : v ∈ C) :
    P.filter (Bare G v) = if v ∈ S then C \ S else C ∩ S := by
  have hBal := regular_closed_support_balance hP hDeg hSP hInd hS hCP hClosed
  have hPart := card_sdiff_add_card_inter C S
  have hD := hDeg v (hCP hv)
  change (P.filter (Bare G v)).card = 2 at hD
  by_cases hvS : v ∈ S
  · rw [if_pos hvS]
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨hwP, hvw⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨hClosed v hv w hwP hvw,
        (regular_support_edge_crosses hP hDeg hSP hInd hS (hCP hv) hwP hvw).mp hvS⟩
    · omega
  · rw [if_neg hvS]
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨hwP, hvw⟩ := mem_filter.mp hw
      exact mem_inter.mpr ⟨hClosed v hv w hwP hvw,
        (regular_support_edge_crosses hP hDeg hSP hInd hS hwP (hCP hv) (flipBare hvw)).mpr hvS⟩
    · omega

open Classical in
theorem regular_four_component_equal_rows
    {G : SimpleGraph (Fin 67)} {P S C : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) (hS : S.card = 6)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C)
    (hC4 : C.card = 4) {v w : Fin 67} (hv : v ∈ C) (hw : w ∈ C) (hNo : ¬ Bare G v w) :
    P.filter (Bare G v) = P.filter (Bare G w) := by
  rw [regular_four_component_row hP hDeg hSP hInd hS hCP hClosed hC4 hv,
    regular_four_component_row hP hDeg hSP hInd hS hCP hClosed hC4 hw]
  by_cases hvS : v ∈ S
  · simp only [if_pos hvS]
    have hwS : w ∈ S := by
      by_contra h
      have hx : w ∈ P.filter (Bare G v) := by
        rw [regular_four_component_row hP hDeg hSP hInd hS hCP hClosed hC4 hv, if_pos hvS]
        exact mem_sdiff.mpr ⟨hw, h⟩
      exact hNo (mem_filter.mp hx).2
    rw [if_pos hwS]
  · simp only [if_neg hvS]
    have hwS : w ∉ S := by
      intro h
      have hx : w ∈ P.filter (Bare G v) := by
        rw [regular_four_component_row hP hDeg hSP hInd hS hCP hClosed hC4 hv, if_neg hvS]
        exact mem_inter.mpr ⟨hw, h⟩
      exact hNo (mem_filter.mp hx).2
    rw [if_neg hwS]

#print axioms regular_four_component_equal_rows
end Erdos151.Order67.RankTwelveCrossing
