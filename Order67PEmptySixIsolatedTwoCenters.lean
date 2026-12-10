import Order67PEmptySixIsolatedGradeTenRemaining

/-! The high bare graph around an isolated-branch (10,5) high. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_isolated_two_centers
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    {v : Fin 67} (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv5 : spokes G H v = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let L := H.filter (Bare G v)
    ∃ w ∈ X.erase v, X = insert v (insert w L) ∧ w ∉ L ∧
      L.card = 5 ∧ L ⊆ X ∧ G.IsIndepSet L ∧
      (∀ x ∈ L, bareDegree G x ≤ 9) := by
  intro U X L
  have hUH : U ⊆ H := filter_subset _ _
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,show U.card = 6 from hCount]
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun he => by
    have := (mem_filter.mp he).2
    omega⟩
  have hLSub : L ⊆ X.erase v := by
    intro x hx
    obtain ⟨hxH,hvx⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨hvx.1.ne.symm,mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxU
    exact hIso x hxH (mem_filter.mp hxU).2 v hv hvx.1.symm
  have hL5 : L.card = 5 := by
    change bareContacts G H v = 5
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) v
    omega
  have hLInd : G.IsIndepSet L :=
    (bare_row_independent (G := G) v).mono (coe_subset.mpr (fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩))
  have hOne : ((X.erase v) \ L).card = 1 := by
    rw [card_sdiff_of_subset hLSub,card_erase_of_mem hvX,hX7,hL5]
  obtain ⟨w,hw⟩ := card_eq_one.mp hOne
  have hwOut : w ∈ (X.erase v) \ L := hw.symm ▸ (by simp : w ∈ ({w} : Finset (Fin 67)))
  obtain ⟨hwX,hwL⟩ := mem_sdiff.mp hwOut
  have hErase : X.erase v = insert w L := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxL : x ∈ L
      · exact mem_insert_of_mem hxL
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hx,hxL⟩)))
    · exact insert_subset hwX hLSub
  have hXEq : X = insert v (insert w L) := by rw [← hErase,insert_erase hvX]
  refine ⟨w,hwX,hXEq,hwL,hL5,hLSub.trans (erase_subset _ _),hLInd,?_⟩
  intro x hx
  have hxX := mem_of_mem_erase (hLSub hx)
  obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
  have hSub : H.filter (Bare G x) ⊆ {v,w} := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyU : y ∉ U := fun he => hIso y hyH (mem_filter.mp he).2 x hxH hxy.1.symm
    have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,hyU⟩
    rw [hXEq] at hyX
    rcases mem_insert.mp hyX with he | he
    · exact mem_insert.mpr (Or.inl he)
    · rcases mem_insert.mp he with he | hyL
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr he))
      · exact False.elim (hLInd hx hyL hxy.1.ne hxy.1)
  have hTwo := card_le_card hSub
  rw [card_pair (ne_of_mem_erase hwX).symm] at hTwo
  change bareContacts G H x ≤ 2 at hTwo
  obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
  have hx8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
  have h8 := hSpokes x hxH
  omega

#print axioms noP_six_isolated_two_centers
end Erdos151.Order67.ThirteenHighThirteen
