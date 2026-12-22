import Order67ThirteenHighElevenZeroSixSpokeNineSixLowSlot
import Order67MixedNonbareHolderSlots

/-! A low private slot gains at most half its high holder count above two places. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (fiber fiber_contact fiber_private fiber_card_le_two)

open Classical in
theorem rank_eleven_six_spoke_nine_six_low_slot_linear_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (haH : a ∉ H) :
    let A := bareRow G u
    let P := fiber G A (lows H \ A) a
    let Q := fiber G A (H \ A) a
    2 * (P.card + Q.card) ≤ 4 + Q.card := by
  intro A P Q
  let S := A ∩ H
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  obtain ⟨_,hPair⟩ := rank_eleven_six_spoke_nine_six_fiber_geometry c hH hAlpha hSp hGrade hu hu9 hu6
  have hQP (x : Fin 67) (hx : x ∈ Q) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hPL (x : Fin 67) (hx : x ∈ P) : x ∉ H :=
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
  have hPP (x : Fin 67) (hx : x ∈ P) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hQH (x : Fin 67) (hx : x ∈ Q) : x ∈ H :=
    (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hNoTriple (T : Finset (Fin 67)) (hTQ : T ⊆ Q) (hT3 : T.card = 3) (hTI : G.IsIndepSet T) : False :=
    rank_eleven_six_spoke_nine_six_no_independent_private_triple c hH hAlpha hSp hGrade
      hu hu9 hu6 ha hT3 (fun x hx => hQP x (hTQ hx)) hTI
  have hClique : G.IsClique (P : Set (Fin 67)) := by
    intro x hx y hy hn
    by_contra h
    exact hPL x hx (hPair a ha x y (hPP x hx) (hPP y hy) hn h).2.1
  have hCross (x : Fin 67) (hx : x ∈ Q) (y : Fin 67) (hy : y ∈ P) : G.Adj x y := by
    by_contra h
    have hne : x ≠ y := fun he => hPL y hy (he ▸ hQH x hx)
    exact hPL y hy (hPair a ha x y (hQP x hx) (hPP y hy) hne h).2.2
  have hQ4 : Q.card ≤ 4 := by
    by_cases hPure : ∃ x ∈ Q, PureAt G x
    · obtain ⟨x,hx,hPure⟩ := hPure
      have hMiss (z : Fin 67) (hz : z ∈ Q) : ¬ G.Adj x z :=
        fun h => (hPure a (fiber_contact hx).2).2 ⟨z,h.symm,(fiber_contact hz).2⟩
      have hRestCl : G.IsClique (Q.erase x : Set (Fin 67)) := by
        intro y hy z hz hne
        change y ∈ Q.erase x at hy
        change z ∈ Q.erase x at hz
        by_contra hn
        have hyQ := mem_of_mem_erase hy
        have hzQ := mem_of_mem_erase hz
        have hI : G.IsIndepSet ({x,y,z} : Finset (Fin 67)) := indep_insert_of_misses
          (indep_insert_of_misses (by simp : G.IsIndepSet ({z} : Finset (Fin 67)))
            (fun w hw => by rw [mem_singleton.mp hw]; exact hn))
          (fun w hw => hMiss w (insert_subset hyQ (singleton_subset_iff.mpr hzQ) hw))
        have hT3 : ({x,y,z} : Finset (Fin 67)).card = 3 := by
          rw [card_insert_of_notMem (by simp [Ne.symm (ne_of_mem_erase hy),Ne.symm (ne_of_mem_erase hz)]),card_pair hne]
        exact hNoTriple _ (insert_subset hx (insert_subset hyQ (singleton_subset_iff.mpr hzQ))) hT3 hI
      have he : fiber G A (Q.erase x) a = Q.erase x :=
        filter_eq_self.mpr fun z hz => (mem_filter.mp (mem_of_mem_erase hz)).2
      have hBound : (Q.erase x).card ≤ 2 := he ▸ fiber_card_le_two c.fourFree
        (fun y hy z hz hne => hRestCl (mem_filter.mp hy).1 (mem_filter.mp hz).1 hne)
      rw [card_erase_of_mem hx] at hBound
      omega
    · push Not at hPure
      let Y := Q.filter (fun x => bareDegree G x = 9)
      let Z := Q.filter (fun x => bareDegree G x ≠ 9)
      have hY : Y.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        by_contra hne
        obtain ⟨hxQ,hx9⟩ := mem_filter.mp hx
        obtain ⟨hyQ,hy9⟩ := mem_filter.mp hy
        exact rank_eleven_six_spoke_nine_six_low_slot_no_two_impure_nines
          c hH hAlpha hSp hGrade hu hu9 hu6 ha haH (hQH x hxQ) (hQH y hyQ)
          (hQP x hxQ) (hQP y hyQ) hne hx9 hy9 (hPure x hxQ) (hPure y hyQ)
      have hZcl : G.IsClique (Z : Set (Fin 67)) := by
        intro x hx y hy hne
        by_contra hn
        obtain ⟨hxQ,hx9⟩ := mem_filter.mp hx
        obtain ⟨hyQ,hy9⟩ := mem_filter.mp hy
        have h := rank_eleven_six_spoke_nine_six_low_pair_requires_grade_nines
          c hH hAlpha hSp hGrade hu hu9 hu6 ha (hQP x hxQ) (hQP y hyQ) hne hn
        have he : ({x,y} : Finset (Fin 67)).filter (fun z => bareDegree G z = 9) = ∅ := by
          ext z
          simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
          rintro ⟨rfl | rfl,hz⟩
          · exact hx9 hz
          · exact hy9 hz
        rw [he,union_empty] at h
        change 4 ≤ (S.filter (fun z => bareDegree G z = 9)).card at h
        have hs := card_le_card (filter_subset (fun z => bareDegree G z = 9) S)
        omega
      have he : fiber G A Z a = Z := filter_eq_self.mpr fun z hz =>
        (mem_filter.mp (mem_filter.mp hz).1).2
      have hZ : Z.card ≤ 2 := he ▸ fiber_card_le_two c.fourFree
        (fun x hx y hy hne => hZcl (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne)
      have hPart := card_filter_add_card_filter_not (s := Q) (fun x => bareDegree G x = 9)
      change Y.card + Z.card = Q.card at hPart
      omega
  exact mixed_holder_slots_linear_of_high_cap c.fourFree hClique hCross hNoTriple hQ4

#print axioms rank_eleven_six_spoke_nine_six_low_slot_linear_budget
end Erdos151.Order67
