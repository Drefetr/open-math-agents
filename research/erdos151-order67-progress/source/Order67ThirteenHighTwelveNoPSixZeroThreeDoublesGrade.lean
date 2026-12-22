import Order67ThirteenHighTwelveNoPSixZeroDoubleCenters

/-! Three double centers force a bare four-cycle on the inactive highs and grade at most nine. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_zero_three_double_centers_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hNoException : ∀ x ∈ H, spokes G H x = 8 → bareContacts G H x = 1) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let A := X.filter fun x => bareContacts G U x = 2
    let D := X.filter fun x => bareContacts G U x = 0
    (X.filter (fun x => bareContacts G U x = 1)).card = 0 →
    A.card = 3 →
    (∀ x ∈ H, bareDegree G x ≤ 9) ∧
      ∃ R ⊆ D, R.card = 2 ∧ (D \ R).card = 2 ∧
        (∀ x ∈ R, H.filter (Bare G x) = D \ R) ∧
        (∀ x ∈ D \ R, H.filter (Bare G x) = R) := by
  intro U X A D hNo1 hA3
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 6 from hCount]
  have hCap : ∀ x ∈ X, bareContacts G U x ≤ 2 :=
    (rank_twelve_no_p_six_zero_exception_leaf_profiles ctx hH hAlpha hP hCount hNoException).2.2.1
  have hPartD : X \ A = D := by
    ext x
    simp only [mem_sdiff,mem_filter,A,D]
    constructor
    · rintro ⟨hxX,hxA⟩
      have hx2 := hCap x hxX
      have hx1 : bareContacts G U x ≠ 1 := by
        intro he
        have hMem : x ∈ X.filter (fun y => bareContacts G U y = 1) := mem_filter.mpr ⟨hxX,he⟩
        have hp := card_pos.mpr ⟨x,hMem⟩
        omega
      exact ⟨hxX,by have hxne : bareContacts G U x ≠ 2 := fun h => hxA ⟨hxX,h⟩; omega⟩
    · rintro ⟨hxX,hx0⟩
      exact ⟨hxX,fun h => by omega⟩
  have hD4 : D.card = 4 := by
    rw [← hPartD,card_sdiff_of_subset (filter_subset _ _),hX7,hA3]
  have hDouble (x : Fin 67) (hx : x ∈ A) :
      bareDegree G x = 9 ∧ spokes G H x = 7 ∧ H.filter (Bare G x) = U.filter (Bare G x) := by
    obtain ⟨hxX,hx2⟩ := mem_filter.mp hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
    exact rank_twelve_no_p_six_zero_double_leaf_center ctx hH hAlpha hP hCount hNoException hxH
      (fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)) hx2
  have hSymm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hyz,hxz⟩ => h.2 ⟨z,hxz,hyz⟩⟩
  have hDA (x : Fin 67) (hx : x ∈ X) (y : Fin 67) (hy : y ∈ A) : ¬ Bare G x y := by
    intro hxy
    have hh : x ∈ H.filter (Bare G y) := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hSymm hxy⟩
    rw [(hDouble y hy).2.2] at hh
    exact (mem_sdiff.mp hx).2 (mem_filter.mp hh).1
  have hDU (x : Fin 67) (hx : x ∈ D) : U.filter (Bare G x) = ∅ := card_eq_zero.mp (mem_filter.mp hx).2
  have hDrow (x : Fin 67) (hx : x ∈ D) : H.filter (Bare G x) ⊆ D := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyU : y ∉ U := fun h => by
      have hh : y ∈ U.filter (Bare G x) := mem_filter.mpr ⟨h,hxy⟩
      simp [hDU x hx] at hh
    have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,hyU⟩
    rw [← hPartD]
    exact mem_sdiff.mpr ⟨hyX,fun hyA => hDA x (mem_filter.mp hx).1 y hyA hxy⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨hpX,hp2⟩ := mem_filter.mp hp
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < bareContacts G U p by omega)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨J,hJ,hpJ,_,_,hR2,hSel,_,_,hGr,hQuota⟩ :=
    rank_twelve_no_p_six_zero_double_leaf_terminal ctx hH hAlpha hP hCount hNoException
      huH hu8 hpH hp8 (hSymm hpu) hp2
  let R := J ∩ D
  let Q := D \ R
  change R.card = 2 at hR2
  have hRsub : R ⊆ D := inter_subset_right
  have hQ2 : Q.card = 2 := by
    change (D \ R).card = 2
    rw [card_sdiff_of_subset hRsub,hD4,hR2]
  have hCross (x : Fin 67) (hx : x ∈ Q) : (J ∩ H).filter (Bare G x) = R := by
    obtain ⟨hxD,hxR⟩ := mem_sdiff.mp hx
    have hxJ : x ∉ J := fun h => hxR (mem_inter.mpr ⟨h,hxD⟩)
    have hLo := hQuota x (mem_filter.mp hxD).1 hxJ
    have hSub : (J ∩ H).filter (Bare G x) ⊆ R := by
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp (mem_filter.mp hy).1
      exact mem_inter.mpr ⟨hyJ,hDrow x hxD (mem_filter.mpr ⟨hyH,(mem_filter.mp hy).2⟩)⟩
    exact eq_of_subset_of_card_le hSub (hR2.symm ▸ hLo)
  have hQrow (x : Fin 67) (hx : x ∈ Q) : H.filter (Bare G x) = R := by
    apply Subset.antisymm
    · intro y hy
      have hyD := hDrow x (mem_sdiff.mp hx).1 hy
      by_contra hyR
      have hyQ : y ∈ Q := mem_sdiff.mpr ⟨hyD,hyR⟩
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
      have hxr := (mem_filter.mp ((hCross x hx).symm ▸ hr)).2
      have hyr := (mem_filter.mp ((hCross y hyQ).symm ▸ hr)).2
      exact (mem_filter.mp hy).2.2 ⟨r,hxr.1.symm,hyr.1.symm⟩
    · intro y hy
      have hh : y ∈ (J ∩ H).filter (Bare G x) := (hCross x hx).symm ▸ hy
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).2,(mem_filter.mp hh).2⟩
  have hRrow (x : Fin 67) (hx : x ∈ R) : H.filter (Bare G x) = Q := by
    apply Subset.antisymm
    · intro y hy
      have hyD := hDrow x (mem_inter.mp hx).2 hy
      refine mem_sdiff.mpr ⟨hyD,fun hyR => ?_⟩
      have hh := (mem_filter.mp hy).2.1
      exact hJ (mem_inter.mp hx).1 (mem_inter.mp hyR).1 hh.ne hh
    · intro y hy
      have hh : x ∈ H.filter (Bare G y) := (hQrow y hy).symm ▸ hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hy).1).1).1,
        hSymm (mem_filter.mp hh).2⟩
  refine ⟨?_,R,hRsub,hR2,hQ2,hRrow,hQrow⟩
  intro x hxH
  by_cases hxU : x ∈ U
  · exact rank_twelve_no_p_mark_grade_le_nine ctx hH hAlpha hP hxH (mem_filter.mp hxU).2
  have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
  by_cases hxA : x ∈ A
  · exact (hDouble x hxA).1.le
  have hxD : x ∈ D := hPartD ▸ mem_sdiff.mpr ⟨hxX,hxA⟩
  have hx2 : bareContacts G H x = 2 := by
    change (H.filter (Bare G x)).card = 2
    by_cases hxR : x ∈ R
    · rw [hRrow x hxR,hQ2]
    · rw [hQrow x (mem_sdiff.mpr ⟨hxD,hxR⟩),hR2]
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
  have hs := ctx.spokesCap x hxH
  have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
  omega

#print axioms rank_twelve_no_p_six_zero_three_double_centers_grade_cap
end Erdos151.Order67
