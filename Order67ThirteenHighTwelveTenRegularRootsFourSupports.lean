import Order67ThirteenHighTwelveThreeMarksNineSevenIncidence
import Order67ThirteenHighTwelveTenRootsFourSupportsPigeonhole

/-! Ten actual regular-root endpoints choose among four supports; three agree. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem ten_regular_roots_three_shared_support
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (family : Fin 4 → Finset (Fin 67))
    (hCover : ∀ S : Finset (Fin 67), S ⊆ H → G.IsIndepSet S → S.card = 8 →
      H.filter (fun z => spokes G H z = 8) ⊆ S → ∃ k, S = family k) :
    ∃ S : Finset (Fin 67), (∃ k, S = family k) ∧
      ∃ X : Finset (Fin 67), X ⊆ H \ S ∧ X.card = 3 ∧
      ∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S := by
  let M := H.filter fun z => spokes G H z = 8
  let U := H \ M
  let T := (univ : Finset (Fin 4)).image family
  have hU : U.card = 10 := by
    change (H \ M).card = 10
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hm]
  have hT : T.card ≤ 4 := by
    have hh := card_image_le (s := (univ : Finset (Fin 4))) (f := family)
    simpa [T] using hh
  have hE (x : Fin 67) (hx : x ∈ U) :
      ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 := by
    have hxH := (mem_sdiff.mp hx).1
    have hxM := (mem_sdiff.mp hx).2
    have hx8 : spokes G H x ≠ 8 := fun hh => hxM (mem_filter.mpr ⟨hxH,hh⟩)
    obtain ⟨e,hxJ,hn,hw,hk,hr,_,_,_,hCharge⟩ :=
      three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
    exact ⟨e,hxJ,hn,hw,hk,hr,hCharge⟩
  let f (x : Fin 67) : Finset (Fin 67) :=
    if hx : x ∈ U then (Classical.choose (hE x hx)).J ∩ H else ∅
  have hMaps (x : Fin 67) (hx : x ∈ U) : f x ∈ T := by
    let e := Classical.choose (hE x hx)
    have he := Classical.choose_spec (hE x hx)
    have hWidth : e.width = 8 := he.2.2.1
    have hMarkCount : e.markCount = 3 := he.2.2.2.1
    have hEm : e.marks.card = 3 := hm
    have hAllMarks : e.marks ⊆ e.J := by
      have hh := card_sdiff_add_card_inter e.marks e.J
      rw [inter_comm] at hh
      change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
      have hz : (e.marks \ e.J).card = 0 := by omega
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    have hInd : G.IsIndepSet (e.J ∩ H : Finset (Fin 67)) := by
      intro a ha b hb hab hadj
      exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab hadj
    have hMsub : M ⊆ e.J ∩ H := by
      intro z hz
      exact mem_inter.mpr ⟨hAllMarks hz,(mem_filter.mp hz).1⟩
    obtain ⟨k,hk⟩ := hCover (e.J ∩ H) inter_subset_right hInd hWidth hMsub
    change (if hx : x ∈ U then (Classical.choose (hE x hx)).J ∩ H else ∅) ∈ T
    simp only [dif_pos hx]
    exact mem_image.mpr ⟨k,mem_univ _,hk.symm⟩
  obtain ⟨S,hST,hFiber⟩ := ten_roots_four_supports_three_fiber U T f hU hT hMaps
  obtain ⟨X,hXsub,hXcard⟩ := exists_subset_card_eq hFiber
  have hFamily : ∃ k, S = family k := by
    obtain ⟨k,_,hk⟩ := mem_image.mp hST
    exact ⟨k,hk.symm⟩
  have hRoot (x : Fin 67) (hx : x ∈ X) :
      ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S := by
    have hxf := hXsub hx
    have hxU := (mem_filter.mp hxf).1
    let e := Classical.choose (hE x hxU)
    have he := Classical.choose_spec (hE x hxU)
    have hEq : e.J ∩ H = S := by
      have hfEq := (mem_filter.mp hxf).2
      simpa only [f,dif_pos hxU] using hfEq
    exact ⟨e,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2,hEq⟩
  have hXroot : X ⊆ H \ S := by
    intro x hx
    have hxU := (mem_filter.mp (hXsub hx)).1
    obtain ⟨e,hxJ,_,_,_,_,_,heq⟩ := hRoot x hx
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hxU).1,?_⟩
    intro hxS
    have hxInt : x ∈ e.J ∩ H := heq.symm ▸ hxS
    exact hxJ (mem_inter.mp hxInt).1
  exact ⟨S,hFamily,X,hXroot,hXcard,hRoot⟩

#print axioms ten_regular_roots_three_shared_support
end Erdos151.Order67.AfterIsolation
