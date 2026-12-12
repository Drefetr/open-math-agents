import Order67ThirteenHighTwelveThreeMarksRegularSeventeenLowEnvelope
import Order67ThirteenHighTwelveRegularRootSixteenLowEndpoint
import Order67ThirteenHighTwelveRegularFourSupports
import Mathlib.Combinatorics.Pigeonhole

/-! A 17-low support forces a second distinct support with two actual roots and 16 lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_two_distinct_realized_reservoirs
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ S₁ X₁ D₁ S₂ X₂ D₂ : Finset (Fin 67), S₁ ≠ S₂ ∧
      S₁ ⊆ H ∧ G.IsIndepSet S₁ ∧ S₁.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S₁ ∧ X₁ ⊆ H \ S₁ ∧ X₁.card = 3 ∧
      (∀ x ∈ X₁, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S₁) ∧
      D₁ = (lows H).filter (fun l => bareContacts G S₁ l = 0) ∧ 17 ≤ D₁.card ∧
      (∀ T ⊆ D₁, Safe G T → T.card ≤ 5) ∧
      S₂ ⊆ H ∧ G.IsIndepSet S₂ ∧ S₂.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S₂ ∧ X₂ ⊆ S₁ ∧ X₂ ⊆ H \ S₂ ∧ X₂.card = 2 ∧
      (∀ x ∈ X₂, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S₂) ∧
      D₂ = (lows H).filter (fun l => bareContacts G S₂ l = 0) ∧ 16 ≤ D₂.card ∧
      (∀ T ⊆ D₂, Safe G T → T.card ≤ 5) := by
  obtain ⟨S₁,X₁,D₁,hSsub,hSind,hS8,hMarks,hXsub,hX3,hRoot,hDef,hD17,hOrd,hAlphaD,hSafe⟩ :=
    three_marks_regular_seventeen_low_envelope ctx hH hAlpha hP h hm hRows
  obtain ⟨family,hCover⟩ := three_marks_regular_four_supports ctx hH hAlpha h hm hRows
  let M := H.filter fun z => spokes G H z = 8
  let U := S₁ \ M
  let K := (univ : Finset (Fin 4)).image family
  have hU : U.card = 5 := by
    change (S₁ \ M).card = 5
    rw [card_sdiff_of_subset hMarks,hS8,hm]
  have hK : K.card ≤ 4 := by
    have hh := card_image_le (s := (univ : Finset (Fin 4))) (f := family)
    simpa [K] using hh
  have hS1K : S₁ ∈ K := by
    obtain ⟨i,hi⟩ := hCover S₁ hSsub hSind hS8 hMarks
    exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
  have hK3 : (K.erase S₁).card ≤ 3 := by
    rw [card_erase_of_mem hS1K]
    omega
  have hE (x : Fin 67) (hx : x ∈ U) :
      ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧
        16 ≤ ((lows H).filter fun l => bareContacts G (e.J ∩ H) l = 0).card ∧
        ∀ l ∈ (lows H).filter (fun l => bareContacts G (e.J ∩ H) l = 0),
          ∀ y ∈ e.J ∩ H, ¬ G.Adj y l := by
    have hxS := (mem_sdiff.mp hx).1
    have hxH := hSsub hxS
    have hx8 : spokes G H x ≠ 8 := fun hh => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxH,hh⟩)
    exact regular_root_sixteen_low_endpoint ctx hH hAlpha hP h hm hRows hxH hx8
  let f (x : Fin 67) : Finset (Fin 67) :=
    if hx : x ∈ U then (Classical.choose (hE x hx)).J ∩ H else ∅
  have hMaps (x : Fin 67) (hx : x ∈ U) : f x ∈ K.erase S₁ := by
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
    obtain ⟨i,hi⟩ := hCover (e.J ∩ H) inter_subset_right hInd hWidth hMsub
    have hMem : e.J ∩ H ∈ K := mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
    have hNe : e.J ∩ H ≠ S₁ := by
      intro hEq
      have hxS := (mem_sdiff.mp hx).1
      have hxE : x ∈ e.J ∩ H := hEq.symm ▸ hxS
      exact he.1 (mem_inter.mp hxE).1
    change (if hx : x ∈ U then (Classical.choose (hE x hx)).J ∩ H else ∅) ∈ K.erase S₁
    simp only [dif_pos hx]
    exact mem_erase.mpr ⟨hNe,hMem⟩
  have hSize : (K.erase S₁).card * 1 < U.card := by omega
  obtain ⟨S₂,hS2K,hFiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hMaps hSize
  have hFiber2 : 2 ≤ (U.filter fun x => f x = S₂).card := by omega
  obtain ⟨X₂,hX2sub,hX2card⟩ := exists_subset_card_eq hFiber2
  have hRoot2 (x : Fin 67) (hx : x ∈ X₂) :
      ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S₂ ∧
        16 ≤ ((lows H).filter fun l => bareContacts G S₂ l = 0).card ∧
        ∀ l ∈ (lows H).filter (fun l => bareContacts G S₂ l = 0), ∀ y ∈ S₂, ¬ G.Adj y l := by
    have hxf := hX2sub hx
    have hxU := (mem_filter.mp hxf).1
    let e := Classical.choose (hE x hxU)
    have he := Classical.choose_spec (hE x hxU)
    have hEq : e.J ∩ H = S₂ := by
      have hfEq := (mem_filter.mp hxf).2
      simpa only [f,dif_pos hxU] using hfEq
    refine ⟨e,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,hEq,?_,?_⟩
    · have hg := he.2.2.2.2.2.2.1
      change 16 ≤ ((lows H).filter fun l => bareContacts G (e.J ∩ H) l = 0).card at hg
      simpa only [hEq] using hg
    · have hg := he.2.2.2.2.2.2.2
      change ∀ l ∈ (lows H).filter (fun l => bareContacts G (e.J ∩ H) l = 0),
        ∀ y ∈ e.J ∩ H, ¬ G.Adj y l at hg
      simpa only [hEq] using hg
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X₂.card by omega)
  obtain ⟨e,hxe,hn,hw,hk,hr,hCharge,heq,hD16,hOrd2⟩ := hRoot2 x hx
  have hS2sub : S₂ ⊆ H := by rw [← heq]; exact inter_subset_right
  have hS2ind : G.IsIndepSet S₂ := by
    rw [← heq]
    intro a ha b hb hab hadj
    exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab hadj
  have hS2card : S₂.card = 8 := by rw [← heq]; exact hw
  have hEm : e.marks.card = 3 := hm
  have hAllMarks : e.marks ⊆ e.J := by
    have hh := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hh
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
    have hz : (e.marks \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hMarks2 : M ⊆ S₂ := by
    rw [← heq]
    intro z hz
    exact mem_inter.mpr ⟨hAllMarks hz,(mem_filter.mp hz).1⟩
  let D₂ := (lows H).filter fun l => bareContacts G S₂ l = 0
  have hDis : Disjoint S₂ D₂ := Finset.disjoint_left.mpr (fun z hzS hzD =>
    (mem_sdiff.mp (mem_filter.mp hzD).1).2 (hS2sub hzS))
  have hSafe2 (T : Finset (Fin 67)) (hT : T ⊆ D₂) (hTgood : Safe G T) : T.card ≤ 5 :=
    eight_independent_highs_disjoint_safe_low_bound ctx.no14 S₂ D₂ T hS2ind hS2card hDis hT hTgood
      (fun y hy l hl => hOrd2 l hl y hy)
  have hRoot2out (z : Fin 67) (hz : z ∈ X₂) :
      ∃ e : Endpoint G H (bareRow G z), z ∉ e.J ∧ e.J.card = 12 ∧
        e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow z = 4 ∧
        (∑ y ∈ (H \ e.J).erase z, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S₂ := by
    obtain ⟨e,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,_⟩ := hRoot2 z hz
    exact ⟨e,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hX2S : X₂ ⊆ S₁ := fun z hz => (mem_sdiff.mp (mem_filter.mp (hX2sub hz)).1).1
  have hX2out : X₂ ⊆ H \ S₂ := by
    intro z hz
    obtain ⟨e,hzJ,_,_,_,_,_,heq,_,_⟩ := hRoot2 z hz
    refine mem_sdiff.mpr ⟨hSsub (hX2S hz),?_⟩
    intro hzS
    exact hzJ (mem_inter.mp (heq.symm ▸ hzS)).1
  have hNe : S₁ ≠ S₂ := (mem_erase.mp hS2K).1.symm
  exact ⟨S₁,X₁,D₁,S₂,X₂,D₂,hNe,hSsub,hSind,hS8,hMarks,hXsub,hX3,hRoot,hDef,hD17,hSafe,
    hS2sub,hS2ind,hS2card,hMarks2,hX2S,hX2out,hX2card,hRoot2out,rfl,hD16,hSafe2⟩

#print axioms three_marks_two_distinct_realized_reservoirs
end Erdos151.Order67.AfterIsolation
