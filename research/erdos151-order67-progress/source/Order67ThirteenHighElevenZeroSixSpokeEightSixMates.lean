import Order67ThirteenHighElevenZeroSixSpokeEightSixGeometry
import Order67ThirteenHighElevenZeroSixSpokeNineExtras
import Order67DominatingEightPrivate
import Order67AtMostFiveHighCommon

/-! A pure eight-six center needs a high mate outside the two indicated types. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts oneContact fiber fiber_private fiber_card_le_two sum_fiber_sizes)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_eight_six_has_other_mate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hu : u ∈ H) (hu8 : bareDegree G u = 8) (hu6 : spokes G H u = 6) :
    ∃ x ∈ bareRow G u ∩ H, ¬ ((bareDegree G x = 8 ∧ spokes G H x = 6) ∨
      (bareDegree G x = 9 ∧ spokes G H x = 5)) := by
  by_contra! hn
  let A := bareRow G u
  let S := A ∩ H
  let L := A \ H
  let O := univ \ A
  let Q := oneContact G A O
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hS2 : S.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hL6 : L.card = 6 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at h
    omega
  obtain ⟨_,hDom,hFib,_⟩ := rank_eleven_six_spoke_no_nine_six_eight_six_geometry
    c hH hAlpha hSp hGrade hNo hu hu8 hu6
  have hPure (x : Fin 67) (hx : x ∈ S) : PureAt G x := by
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    rcases hn x hx with ⟨hx8,hx6⟩ | ⟨hx9,hx5⟩
    · exact (rank_eleven_six_spoke_no_nine_six_eight_six_geometry
        c hH hAlpha hSp hGrade hNo hxH hx8 hx6).1
    · intro y hxy
      by_contra hb
      have hux := (mem_filter.mp hxA).2
      have hxu : Bare G x u := ⟨hux.1.symm,fun ⟨z,hzx,hzu⟩ => hux.2 ⟨z,hzu,hzx⟩⟩
      have h := rank_eleven_six_spoke_nine_five_impure_forces_grade_nine_mates
        c hH hAlpha hSp hGrade hxH hx9 hx5 hxy hb hu hxu
      omega
  have hHigh (x : Fin 67) (hx : x ∈ S) : G.degree x ≤ 9 := by
    have he : G.neighborFinset x = bareRow G x := by
      ext y
      simp only [mem_neighborFinset,bareRow,mem_filter,mem_univ,true_and]
      exact ⟨hPure x hx y,fun h => h.1⟩
    rw [←card_neighborFinset_eq_degree,he,TwelveHighUpper.bare_row_card]
    exact hGrade x (mem_inter.mp hx).2
  have hNoSafe : ¬ ∃ I : Finset (Fin 67), 14 ≤ I.card ∧ Safe G I :=
    fun ⟨I,hI,hSafe⟩ => by have := c.no14 I hSafe; omega
  have hHighSum := sum_le_sum hHigh
  have hLowSum := sum_le_sum (s := L) (g := fun _ => 13)
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  rw [sum_const,smul_eq_mul,hS2] at hHighSum
  rw [sum_const,smul_eq_mul,hL6] at hLowSum
  have hPart := sum_sdiff (f := fun x => G.degree x) (inter_subset_left : A ∩ H ⊆ A)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ L, G.degree x) + (∑ x ∈ S, G.degree x) = ∑ x ∈ A, G.degree x at hPart
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have huO : u ∈ O := mem_sdiff.mpr ⟨mem_univ _,huA⟩
  have hU : ordinaryContacts G A u = 8 := by
    change (A.filter (G.Adj u)).card = 8
    rw [(filter_eq_self (s := A)).mpr (fun x hx => (mem_filter.mp hx).2.1),hA8]
  have hEx := single_le_sum (s := O) (f := fun x => ordinaryContacts G A x - 2)
    (fun _ _ => Nat.zero_le _) huO
  have hLed := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + Q.card = 2 * (67 - A.card) +
    (∑ x ∈ O, (ordinaryContacts G A x - 2)) at hLed
  have hLower : 28 ≤ Q.card := by omega
  let V := lows H \ A
  let W := (H \ A).erase u
  have hLowClique (a : Fin 67) (ha : a ∈ A) : G.IsClique (fiber G A V a : Set (Fin 67)) := by
    intro x hx y hy hxy
    have hxV : x ∈ V := (mem_filter.mp hx).1
    have hyV : y ∈ V := (mem_filter.mp hy).1
    exact hFib a ha x y (fiber_private hx (mem_sdiff.mp hxV).2) (fiber_private hy (mem_sdiff.mp hyV).2)
      (mem_sdiff.mp (mem_sdiff.mp hxV).1).2 (mem_sdiff.mp (mem_sdiff.mp hyV).1).2 hxy
  have hV : (oneContact G A V).card ≤ 16 := by
    rw [←sum_fiber_sizes]
    have h := sum_le_sum (s := A) (fun a ha => fiber_card_le_two c.fourFree (hLowClique a ha))
    simpa [hA8] using h
  have hCover : Q ⊆ oneContact G A V ∪ W := by
    intro x hx
    obtain ⟨hxO,hxOne⟩ := mem_filter.mp hx
    obtain ⟨_,hxA⟩ := mem_sdiff.mp hxO
    by_cases hxH : x ∈ H
    · have hne : x ≠ u := fun h => by
        subst x
        change ordinaryContacts G A u = 1 at hxOne
        omega
      exact mem_union_right _ (mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hxH,hxA⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hxH⟩,hxA⟩,hxOne⟩)
  have hUpper := (card_le_card hCover).trans (card_union_le _ _)
  have hHpart := card_sdiff_add_card_inter H A
  rw [inter_comm H A] at hHpart
  change (H \ A).card + S.card = H.card at hHpart
  have hW := card_erase_add_one (mem_sdiff.mpr ⟨hu,huA⟩)
  change W.card + 1 = (H \ A).card at hW
  omega

#print axioms rank_eleven_six_spoke_no_nine_six_eight_six_has_other_mate
end Erdos151.Order67
