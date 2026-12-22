import Order67ThirteenHighTwelveGradeTenCoreContacts
import Order67ThirteenHighTwelveAllNineWeighted

/-! A width-eight omitted core has a bare edge, and a sparse such core contains an ordinary-independent triple. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_width_eight_sparse_core_has_triple {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    let O := H \ I
    (∀ v ∈ H, spokes G H v ≤ 7) → (I ∩ H).card = 8 →
    (∃ x ∈ O, ∃ y ∈ O, bareDegree G x = 10 ∧ Bare G x y) ∧
    ((∀ x ∈ O, bareContacts G O x ≤ 2) → ∃ T ⊆ O, G.IsIndepSet T ∧ T.card = 3) := by
  intro H O hSp hw
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,fun v hv => (hSp v hv).trans (by decide)⟩
  obtain ⟨⟨x,hx,hb⟩,hNoA⟩ := rank_twelve_no_eight_weighted_grade_ten_no_nine_seven hG hc hNo hAlpha hSp
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hx,fun hi => by
    have h := rank_twelve_no_mark_no_selected_ten ctx hH hAlpha hSp hNoA hI hn x (mem_inter.mpr ⟨hi,hx⟩)
    omega⟩
  obtain ⟨hOne,hThree⟩ := rank_twelve_width_eight_grade_ten_meets_core ctx hH hAlpha hSp hNoA hI hn hw hx hb
  obtain ⟨y,hy⟩ := card_pos.mp hOne
  refine ⟨⟨x,hxO,y,(mem_filter.mp hy).1,hb,(mem_filter.mp hy).2⟩,?_⟩
  intro hSmall
  have hMany : ∃ v ∈ I ∩ H, 3 ≤ bareContacts G H v := by
    by_contra! h
    have ha := hThree (fun v hv => by have := h v hv; omega)
    have hb := hSmall x hxO
    change 3 ≤ bareContacts G O x at ha
    omega
  obtain ⟨v,hv,hv3⟩ := hMany
  let A := H.filter (Bare G v)
  have hAO : A ⊆ O := by
    intro u hu
    obtain ⟨huH,hvu⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨huH,fun hi => hI (mem_inter.mp hv).1 hi hvu.1.ne hvu.1⟩
  have hA : G.IsIndepSet A := (TwelveHighUpper.bare_row_independent v).mono (by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 3 ≤ A.card from hv3)
  exact ⟨T,hT.trans hAO,hA.mono (coe_subset.mpr hT),ht⟩

#print axioms rank_twelve_width_eight_sparse_core_has_triple
end Erdos151.Order67
