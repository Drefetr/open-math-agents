import Order67ThirteenHighElevenZeroUniqueThreeNoAProfile
import Order67ThirteenHighElevenIsolatedShortage

/-! Every exterior column has exactly two old-row contacts in the no-A profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_no_old_A_columns
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7) :
    ∀ w ∈ H \ insert p (H.filter (Bare G p)), bareContacts G (H.filter (Bare G p)) w = 2 := by
  let B := bareRow G p
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  obtain ⟨hDef,hSum,_⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  change (∑ x ∈ S, bareDegree G x) = 68 at hSum
  have hBHigh : B ∩ H = S := by ext x; simp [B,S,bareRow,and_comm]
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hBInd
    (ordinary_local_of_maximum_independent hBInd (hB11.trans hAlpha.symm)) hB11
  change 74 ≤ effective G B at hEff
  have hpB : p ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hOut : W ⊆ (H \ B).erase p := by
    intro w hw
    obtain ⟨hwH,hwout⟩ := mem_sdiff.mp hw
    refine mem_erase.mpr ⟨fun h => hwout (h ▸ mem_insert_self _ _),mem_sdiff.mpr ⟨hwH,?_⟩⟩
    exact fun hb => hwout (mem_insert_of_mem (mem_filter.mpr ⟨hwH,(mem_filter.mp hb).2⟩))
  have hPContacts : bareContacts G B p = 11 := by
    have hf : B.filter (Bare G p) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    change (B.filter (Bare G p)).card = 11
    rw [hf,hB11]
  have hLowEq : bareContacts G (B \ H) p = (B \ H).card := by
    change ((B \ H).filter (Bare G p)).card = _
    rw [show (B \ H).filter (Bare G p) = B \ H from
      filter_eq_self.mpr fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2]
  have hLow3 : (B \ H).card = 3 := by
    have hPart := card_sdiff_add_card_inter B H
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hDisj : Disjoint W (isolates G H) := by simp [hEmpty]
  have hShort := rank_eleven_isolated_marked_budget_with_omitted_shortages c hH hIso
    hBInd (mem_sdiff.mpr ⟨hpH,hpB⟩) hOut hDisj
  have hBD : sevenDeficit G H B = 4 := by
    unfold sevenDeficit
    rw [hBHigh]
    exact hDef
  simp [hEmpty,hB11,hLowEq,hLow3,hBD,hBHigh] at hShort
  have hRaw := bareDegree_sum_eq_effective_add_excess hBInd
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    ∑ x ∈ univ \ B, (bareContacts G B x - 2) at hRaw
  have hLow := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,hLow3] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left,hBHigh] at hSplit
  intro w hw
  change bareContacts G S w = 2
  have hLowContact := single_le_sum (s := W) (f := fun x => 2 - bareContacts G S x)
    (fun _ _ => Nat.zero_le _) hw
  have hMon := card_le_card (filter_subset_filter (Bare G w) (show S ⊆ B from hBHigh ▸ inter_subset_left))
  change bareContacts G S w ≤ bareContacts G B w at hMon
  obtain ⟨hwp,hwB⟩ := mem_erase.mp (hOut hw)
  have hPair : ({p,w} : Finset (Fin 67)) ⊆ univ \ B :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpB⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hwB).2⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G B x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hwp.symm),sum_singleton] at hEx
  omega

#print axioms rank_eleven_zero_unique_three_no_old_A_columns
end Erdos151.Order67
