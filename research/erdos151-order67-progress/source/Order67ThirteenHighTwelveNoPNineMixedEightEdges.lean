import Order67ThirteenHighTwelveNoPNineMixedBare
import Order67ThirteenHighTwelveNoPLargeNoMixed

/-! The nine-mark probe forbids an eight-spoke triangle with empty bare high rows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_nine_has_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9) :
    ∃ u ∈ H, spokes G H u = 8 ∧ ∃ v ∈ H, spokes G H v ≠ 8 ∧ G.Adj u v := by
  by_contra! h
  exact rank_twelve_no_p_large_no_mixed_eight_spokes_impossible ctx hH hAlpha hP (by rw [h9]; decide) h

open Classical in
private theorem nine_probe_no_zero_triangle
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {t v a b c : Fin 67}
    (K : NineMixedProbe G H t v) (htPos : 0 < bareContacts G H t)
    (haH : a ∈ H) (hbH : b ∈ H) (hcH : c ∈ H)
    (hab : G.Adj a b) (hca : G.Adj c a) (hcb : G.Adj c b)
    (ha0 : bareContacts G H a = 0) (hb0 : bareContacts G H b = 0) (hc0 : bareContacts G H c = 0) : False := by
  have hFail {x y : Fin 67} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y)
      (hxJ : x ∉ K.anchors) (hyJ : y ∉ K.anchors)
      (hx0 : bareContacts G H x = 0) (hy0 : bareContacts G H y = 0) : False := by
    have hxT : x ≠ t := fun he => by rw [← he,hx0] at htPos; omega
    have hyT : y ≠ t := fun he => by rw [← he,hy0] at htPos; omega
    exact K.no_two_short_columns (mem_erase.mpr ⟨hxT,mem_sdiff.mpr ⟨hx,hxJ⟩⟩)
      (mem_erase.mpr ⟨hyT,mem_sdiff.mpr ⟨hy,hyJ⟩⟩) hxy.symm
      (K.zero_high_contacts_short hx0) (K.zero_high_contacts_short hy0)
  by_cases ha : a ∈ K.anchors
  · exact hFail hbH hcH hcb.ne.symm (fun h => K.indep ha h hab.ne hab)
      (fun h => K.indep h ha hca.ne hca) hb0 hc0
  · by_cases hb : b ∈ K.anchors
    · exact hFail haH hcH hca.ne.symm ha (fun h => K.indep h hb hcb.ne hcb) ha0 hc0
    · exact hFail haH hbH hab.ne ha hb ha0 hb0

open Classical in
theorem rank_twelve_no_p_nine_eight_edges_bare
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (haH : a ∈ H) (ha8 : spokes G H a = 8) (hbH : b ∈ H) (hb8 : spokes G H b = 8)
    (hab : G.Adj a b) : Bare G a b := by
  refine ⟨hab,?_⟩
  rintro ⟨c,hca,hcb⟩
  have hcH : c ∈ H := by
    by_contra h
    exact (rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP ha8 h hca.symm).2
      ⟨b,hab.symm,hcb.symm⟩
  have hc8 : spokes G H c = 8 := by
    by_contra h
    exact (rank_twelve_no_p_nine_mixed_bare ctx hH hAlpha hP h9 haH ha8 hcH h hca.symm).2 ⟨b,hab.symm,hcb.symm⟩
  have ha0 := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP haH ha8 hbH hab
    (fun h => h.2 ⟨c,hca,hcb⟩)
  have hb0 := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP hbH hb8 haH hab.symm
    (fun h => h.2 ⟨c,hcb,hca⟩)
  have hc0 := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP hcH hc8 haH hca
    (fun h => h.2 ⟨b,hcb.symm,hab.symm⟩)
  obtain ⟨t,ht,ht8,v,hv,hv8,htv⟩ := rank_twelve_no_p_nine_has_mixed_edge ctx hH hAlpha hP h9
  have htvB := rank_twelve_no_p_nine_mixed_bare ctx hH hAlpha hP h9 ht ht8 hv hv8 htv
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 ht ht8 hv hv8 htv
  have htPos : 0 < bareContacts G H t := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,htvB⟩⟩
  exact nine_probe_no_zero_triangle K htPos haH hbH hcH hab hca hcb ha0 hb0 hc0

#print axioms rank_twelve_no_p_nine_eight_edges_bare
end Erdos151.Order67
