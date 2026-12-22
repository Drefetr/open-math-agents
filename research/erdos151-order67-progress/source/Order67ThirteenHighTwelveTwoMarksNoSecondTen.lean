import Order67ThirteenHighTwelveAfterIsolationTenSixCrossing

/-! A saturated two-mark probe has no second (10,6) high outside its support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_marks_no_second_ten_six_outside
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : 2 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hCols : ∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) :
    ∀ y ∈ (H \ e.J).erase x, ¬ (bareDegree G y = 10 ∧ spokes G H y = 6) := by
  let S := e.J ∩ H
  let Y := (H \ e.J).erase x
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨t,hbt,hat⟩ => h.2 ⟨t,hat,hbt⟩⟩
  intro y hy hType
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hyJ := (mem_sdiff.mp (mem_erase.mp hy).2).2
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hyxBare : ¬ Bare G y x := by
    intro hyxB
    have hh : y ∈ bareRow G x ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm hyxB⟩,hyH⟩
    exact hyJ (hKeep hh)
  have hyHigh : bareContacts G H y = 4 := by
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) y
    rw [he] at hc
    omega
  have hySel : bareContacts G S y = 2 := hCols y hy
  have hNotSub : ¬ H.filter (Bare G y) ⊆ S := by
    intro hSub
    have hSub' : H.filter (Bare G y) ⊆ S.filter (Bare G y) := by
      intro t ht
      exact mem_filter.mpr ⟨hSub ht,(mem_filter.mp ht).2⟩
    have hh := card_le_card hSub'
    change bareContacts G H y ≤ bareContacts G S y at hh
    omega
  obtain ⟨t,htBare,htS⟩ := not_subset.mp hNotSub
  obtain ⟨htH,hyt⟩ := mem_filter.mp htBare
  have htJ : t ∉ e.J := fun htJ => htS (mem_inter.mpr ⟨htJ,htH⟩)
  have htx : t ≠ x := fun he => hyxBare (he ▸ hyt)
  have htY : t ∈ Y := mem_erase.mpr ⟨htx,mem_sdiff.mpr ⟨htH,htJ⟩⟩
  obtain ⟨f,_,_,_,_,_,_,_,_,hOldQ,_,_,_,_,_⟩ :=
    ten_six_remaining_counts ctx hH hAlpha hP hIso hCount hGrade hTight hyH hType.1 hType.2
  have htOld : t ∈ bareRow G y ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hyt⟩,htH⟩
  obtain ⟨ht9,ht7⟩ := hOldQ t htOld
  have htHigh : bareContacts G H t = 2 := by
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) t
    rw [he] at hc
    omega
  have htSel : bareContacts G S t = 2 := hCols t htY
  have hyS : y ∉ S := fun h => hyJ (mem_inter.mp h).1
  have hSub : insert y (S.filter (Bare G t)) ⊆ H.filter (Bare G t) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_filter.mpr ⟨hyH,hSymm hyt⟩
    · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
  have hh := card_le_card hSub
  rw [card_insert_of_notMem (fun h => hyS (mem_filter.mp h).1)] at hh
  change bareContacts G S t + 1 ≤ bareContacts G H t at hh
  omega

#print axioms two_marks_no_second_ten_six_outside
end Erdos151.Order67.AfterIsolation
