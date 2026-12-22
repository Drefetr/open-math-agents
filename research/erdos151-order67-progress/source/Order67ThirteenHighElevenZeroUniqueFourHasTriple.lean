import Order67ThirteenHighElevenZeroUniqueFourAExteriorTriple
import Order67ThirteenHighElevenZeroUniqueFourRowProfile

/-! The unique four-spoke hub has an independent exterior triple of total grade at least 28. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_unique_grade_eleven_nine_seven_has_step
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hp11 : bareDegree G p = 11)
    (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryEnlargementStep G (bareRow G s) J := by
  let A := bareRow G s
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card s).trans hs9
  have hAInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hAInd hLocal hA9
    change 52 ≤ effective G A at hFloor
    have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
    have hC : bareContacts G A s = 9 := by
      change (A.filter (Bare G s)).card = 9
      have hSame : A.filter (Bare G s) = A :=
        filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
      rw [hSame,hA9]
    have hEx := single_le_sum (s := univ \ A)
      (f := fun x => bareContacts G A x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ s,hsA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hAInd
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hHi2 : (A ∩ H).card = 2 := by
      have h := (bare_row_cut (G := G) (H := H) s).1
      change (A ∩ H).card + spokes G H s = bareDegree G s at h
      omega
    have hParts := card_sdiff_add_card_inter A H
    have hLo7 : (A \ H).card = 7 := by omega
    have hLo := sum_le_sum (s := A \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul,hLo7] at hLo
    have hHi := sum_le_sum (s := A ∩ H) (f := bareDegree G) (g := fun _ => 11) (fun x hx => by
      by_cases heq : x = p
      · simp [heq,hp11]
      · exact (hUnique x (mem_inter.mp hx).2 heq).trans (by decide))
    rw [sum_const, smul_eq_mul,hHi2] at hHi
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hSplit
    omega
  exact exists_ordinary_enlargement_step hAInd hNonlocal

#print axioms rank_eleven_unique_grade_eleven_nine_seven_has_step

open Classical in
theorem rank_eleven_zero_unique_four_has_exterior_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) :
    ∃ U ⊆ H \ insert p (H.filter (Bare G p)), G.IsIndepSet U ∧ U.card = 3 ∧
      28 ≤ ∑ x ∈ U, bareDegree G x := by
  obtain ⟨s,hs,hs9,hs7⟩ := rank_eleven_zero_unique_four_hub_row_has_A_spoke
    c hH hAlpha hZero hpH hp11 hp4
  obtain ⟨hsH,hps⟩ := mem_filter.mp hs
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  obtain ⟨J,hJ,hStep⟩ :=
    rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 hs9 hs7 hUnique
  obtain ⟨_,_,hU3,hUsub,hUSum⟩ :=
    rank_eleven_zero_unique_four_nine_seven_successor_profile
      c hH hAlpha hZero hsH hs9 hs7 hpH hp11 hp4 hsp hUnique hJ hStep
  let U := (J ∩ H).erase p
  have hUJ : U ⊆ J := (erase_subset _ _).trans inter_subset_left
  have hUInd : G.IsIndepSet U := fun x hx y hy => hJ (hUJ hx) (hUJ hy)
  exact ⟨U,hUsub,hUInd,hU3,hUSum⟩

#print axioms rank_eleven_zero_unique_four_has_exterior_triple
end Erdos151.Order67
