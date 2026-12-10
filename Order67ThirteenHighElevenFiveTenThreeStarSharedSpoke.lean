import Order67ThirteenHighElevenFiveTenThreeStarIsolateBound

/-! Incidence forced by the degree-ten three-spoke star. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical

/-- At least two isolated eight-spoke highs are adjacent to the same low
bare neighbor of a degree-ten (10,3) high. -/
theorem rank_eleven_five_eights_three_star_shared_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    ∃ x ∈ ManyHigh.bareRow G p \ H,
      2 ≤ ((H.filter fun y => spokes G H y = 8).filter fun u => G.Adj u x).card := by
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  let C := B \ H
  let F := U.filter fun u => ∀ x ∈ C, ¬ G.Adj u x
  let V := U.filter fun u => ∃ x ∈ C, G.Adj u x
  let fiber := fun x : Fin 67 => U.filter fun u => G.Adj u x
  let W := C.biUnion fiber
  have hSp := (rank_eleven_five_eights_degree_ten_exact_three_star
      c hH hAlpha hMany hpH hp10).1
  have hBcard : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
  rw [hSp, hp10] at hCut
  have hBHcard : (B ∩ H).card = 7 := by omega
  have hCcard : C.card = 3 := by
    have hPart := card_sdiff_add_card_inter B H
    change C.card + (B ∩ H).card = B.card at hPart
    rw [hBHcard, hBcard] at hPart
    omega
  have hFcard : F.card ≤ 1 := by
    simpa [U, F, C] using
      rank_eleven_five_eights_three_star_at_most_one_misses_low
        c hH hAlpha hMany hpH hp10
  have hFsub : F ⊆ U := filter_subset _ _
  have hVeq : V = U \ F := by
    ext u
    simp only [V, F, mem_filter, mem_sdiff]
    constructor
    · intro ⟨huU, ⟨x, hxC, hAdj⟩⟩
      refine ⟨huU, ?_⟩
      intro huF
      exact (huF.2 x hxC) hAdj
    · intro ⟨huU, huNotF⟩
      refine ⟨huU, ?_⟩
      by_contra hNo
      have huF : u ∈ U ∧ ∀ x, x ∈ C → ¬ G.Adj u x := ⟨huU, by
          intro x hxC hAdj
          exact hNo ⟨x, hxC, hAdj⟩⟩
      exact huNotF huF
  have hVcard : 4 ≤ V.card := by
    have hPart := card_sdiff_add_card_inter U F
    have hInter : U ∩ F = F := inter_eq_right.mpr hFsub
    rw [hInter, hMany] at hPart
    rw [hVeq]
    omega
  have hVsub : V ⊆ W := by
    intro u hu
    obtain ⟨x, hxC, hAdj⟩ := (mem_filter.mp hu).2
    apply mem_biUnion.mpr
    refine ⟨x, hxC, ?_⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, hAdj⟩
  by_contra hNoShared
  have hFiber (x : Fin 67) (hx : x ∈ C) : (fiber x).card ≤ 1 := by
    by_contra hLarge
    have hTwo : 2 ≤ (fiber x).card := by omega
    exact hNoShared ⟨x, hx, by simpa [fiber, U] using hTwo⟩
  have hWupper : W.card ≤ ∑ x ∈ C, (fiber x).card := card_biUnion_le
  have hSum : (∑ x ∈ C, (fiber x).card) ≤ C.card := by
    calc
      _ ≤ ∑ x ∈ C, (1 : ℕ) := sum_le_sum (fun x hx => hFiber x hx)
      _ = C.card := by simp
  have hContr : False := by
    have hVleW := card_le_card hVsub
    rw [hVeq] at hVcard
    rw [hVeq] at hVleW
    rw [hCcard] at hSum
    omega
  exact hContr

#print axioms rank_eleven_five_eights_three_star_shared_spoke

end Erdos151.Order67
