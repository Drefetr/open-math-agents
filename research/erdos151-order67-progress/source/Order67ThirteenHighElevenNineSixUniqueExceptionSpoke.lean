import Order67ThirteenHighElevenZeroSixSpokeMatchedCutBridge

/-! Under the all-grade-nine / six-spoke cap, every (9,6) row has one unique
low-spoke exception among its three bare high neighbors. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem rank_eleven_all_grade_nine_nine_six_unique_low_spoke_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hu : u ∈ H) (hu6 : spokes G H u = 6) :
    ∃! v, v ∈ bareRow G u ∩ H ∧ spokes G H v ≤ 4 := by
  have hGradeCap : ∀ x ∈ H, bareDegree G x ≤ 9 := fun x hx => (hGrade x hx).le
  have hu9 : bareDegree G u = 9 := hGrade u hu
  obtain ⟨J, hJ, _, hStep, _, _, _, _, _⟩ :=
    rank_eleven_six_spoke_nine_six_ten_successor
      c hH hAlpha hSp hGradeCap hu hu9 hu6
  obtain ⟨_, _, hOldHigh, _, _, hDeficit⟩ :=
    rank_eleven_six_spoke_nine_six_step_profile
      c hH hAlpha hSp hGradeCap hu hu9 hu6 hJ hStep
  have hExists : ∃ v, v ∈ bareRow G u ∩ H ∧ spokes G H v ≤ 4 := by
    obtain ⟨v, hv, hCase⟩ := rank_eleven_six_spoke_nine_six_has_exceptional_high_neighbour
      c hH hAlpha hSp hGradeCap hu hu9 hu6
    refine ⟨v, hv, ?_⟩
    rcases hCase with hSmall | hFewSpokes
    · have hvH := (mem_inter.mp hv).2
      have h := hGrade v hvH
      omega
    · exact hFewSpokes
  obtain ⟨v, hv, hvSp⟩ := hExists
  refine ⟨v, ⟨hv, hvSp⟩, ?_⟩
  intro w hw
  have hwH : w ∈ H := (mem_inter.mp hw.1).2
  have hwS : w ∈ bareRow G u ∩ H := hw.1
  have hwOld : w ∈ J ∩ H := mem_inter.mpr ⟨hOldHigh hwS, hwH⟩
  have hvH : v ∈ H := (mem_inter.mp hv).2
  have hvOld : v ∈ J ∩ H := mem_inter.mpr ⟨hOldHigh hv, hvH⟩
  by_contra hne
  have hPairSub : ({v, w} : Finset (Fin 67)) ⊆ J ∩ H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hvOld
    · exact hwOld
  have hPairBound := sum_le_sum_of_subset_of_nonneg
    (s := ({v, w} : Finset (Fin 67))) (t := J ∩ H)
    (f := fun x => 6 - spokes G H x) hPairSub (fun _ _ _ => Nat.zero_le _)
  have hPairRewrite :
      (∑ x ∈ ({v, w} : Finset (Fin 67)), (6 - spokes G H x)) =
        (6 - spokes G H v) + (6 - spokes G H w) := by
    simp [Ne.symm hne]
  rw [hPairRewrite] at hPairBound
  have hVcost : 2 ≤ 6 - spokes G H v := by omega
  have hWcost : 2 ≤ 6 - spokes G H w := by omega
  omega

theorem rank_eleven_all_grade_nine_nine_six_exception_neighbor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hu : u ∈ H) (hu6 : spokes G H u = 6) :
    ∃ v ∈ bareRow G u ∩ H, (spokes G H v = 3 ∨ spokes G H v = 4) ∧
      ∀ w ∈ bareRow G u ∩ H, w ≠ v → 5 ≤ spokes G H w := by
  obtain ⟨v, hv, hUnique⟩ :=
    rank_eleven_all_grade_nine_nine_six_unique_low_spoke_neighbor
      c hH hAlpha hSp hGrade hu hu6
  have hvCap := hv.2
  have hv := hv.1
  have hGradeCap : ∀ x ∈ H, bareDegree G x ≤ 9 := fun x hx => (hGrade x hx).le
  have hu9 := hGrade u hu
  obtain ⟨J, hJ, _, hStep, _, _, _, _, _⟩ :=
    rank_eleven_six_spoke_nine_six_ten_successor
      c hH hAlpha hSp hGradeCap hu hu9 hu6
  obtain ⟨_, _, hOldHigh, _, _, hDeficit⟩ :=
    rank_eleven_six_spoke_nine_six_step_profile
      c hH hAlpha hSp hGradeCap hu hu9 hu6 hJ hStep
  have hvJ : v ∈ J ∩ H := mem_inter.mpr ⟨hOldHigh hv, (mem_inter.mp hv).2⟩
  have hOne : 6 - spokes G H v ≤ ∑ x ∈ J ∩ H, (6 - spokes G H x) := by
    have hSub : ({v} : Finset (Fin 67)) ⊆ J ∩ H := singleton_subset_iff.mpr hvJ
    have h := sum_le_sum_of_subset_of_nonneg hSub
      (f := fun x => 6 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
    simpa using h
  have hvLower : 3 ≤ spokes G H v := by omega
  have hOther (w : Fin 67) (hw : w ∈ bareRow G u ∩ H) (hNev : w ≠ v) :
      5 ≤ spokes G H w := by
    by_contra! hSmall
    have hwCap : spokes G H w ≤ 4 := by omega
    have hEq := hUnique w ⟨hw, hwCap⟩
    exact hNev hEq
  have hvCap' : spokes G H v ≤ 4 := hvCap
  have hvLower' : 3 ≤ spokes G H v := hvLower
  refine ⟨v, hv, ⟨by omega, ?_⟩⟩
  intro w hw hNev
  exact hOther w hw hNev

#print axioms rank_eleven_all_grade_nine_nine_six_unique_low_spoke_neighbor
#print axioms rank_eleven_all_grade_nine_nine_six_exception_neighbor_profile
end Erdos151.Order67
