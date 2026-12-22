import Order67ThirteenHighElevenMultipleHubTenSixPair
import Order67ThirteenHighElevenMultipleHubLocalProfile
import Order67ThirteenHighElevenUniqueThreeSpokeHubLeafEleven
/-! Old spokes at a unique grade-eleven hub with at most two low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in

theorem rank_eleven_small_hubs_no_ten_six_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hSmall : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 3)
    (hsS : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10) :
    spokes G H s ≠ 6 := by
  intro hs6
  let A := bareRow G s
  let U := (A ∩ H).erase p
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  obtain ⟨hsH,hps⟩ := mem_filter.mp hsS
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _,hsp⟩
  have hpAH : p ∈ A ∩ H := mem_inter.mpr ⟨hpA,hpH⟩
  have hSupport : A ∩ H = insert p U := (insert_erase hpAH).symm
  have hU3 : U.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) s).1
    change (A ∩ H).card + spokes G H s = bareDegree G s at h
    change ((A ∩ H).erase p).card = 3
    rw [card_erase_of_mem hpAH]
    omega
  have hpU : p ∉ U := notMem_erase _ _
  have hLocal : OrdinaryLocal G A := by
    by_contra hNonlocal
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step
      (TwelveHighUpper.bare_row_independent s) hNonlocal
    have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
    obtain ⟨_,_,_,hKeep,_,hCap,_,_,_⟩ :=
      rank_eleven_zero_eights_ten_six_successor_profile c hH hAlpha hZero hsH hs10 hs6 hJ hChain
    have hpJ := hKeep (mem_filter.mpr ⟨hpH,hsp⟩)
    have := hCap p (mem_inter.mpr ⟨hpJ,hpH⟩)
    omega
  have hUcap : ∀ x ∈ U, bareDegree G x ≤ 10 := by
    intro x hx
    have hxAH : x ∈ A ∩ H := by rw [hSupport]; exact mem_insert.mpr (Or.inr hx)
    have hxH := (mem_inter.mp hxAH).2
    have hxs : Bare G s x := (mem_filter.mp (mem_inter.mp hxAH).1).2
    have hxne : p ≠ x := by
      intro he
      subst x
      exact hpU hx
    have hx11le : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    by_contra hn
    have hx11 : bareDegree G x = 11 := by omega
    exact rank_eleven_ten_six_no_two_small_eleven_neighbors c hH hAlpha hpH hp11 (by omega)
      hxH hx11 (hSmall x hxH hx11) hxne hsH hs10 hs6 hsp hxs
  obtain ⟨hUgrade,_⟩ := rank_eleven_small_spoke_local_row_has_two_D
    c hH hAlpha hZero hpH hsH hp11 (by omega) hs10 hs6 hUcap rfl hLocal hSupport hpU hU3
  have hUsubH : U ⊆ H := by
    intro x hx
    have hxQ : x ∈ A ∩ H := by rw [hSupport]; exact mem_insert.mpr (Or.inr hx)
    exact (mem_inter.mp hxQ).2
  have hPos (x : Fin 67) (hx : x ∈ U) : 1 ≤ 7 - spokes G H x := by
    have hh := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (hUsubH hx)
    rw [hUgrade x hx] at hh
    omega
  have hUSum : 3 ≤ ∑ x ∈ U, (7 - spokes G H x) := by
    have hh := sum_le_sum (s := U) (f := fun _ => (1 : ℕ)) (g := fun x => 7 - spokes G H x) hPos
    simpa [hU3] using hh
  have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card s).trans hs10
  have hLow6 : bareContacts G (A \ H) s = 6 := by
    have hh : bareContacts G (A \ H) s = spokes G H s := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [A, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso
    (TwelveHighUpper.bare_row_independent s) (mem_sdiff.mpr ⟨hsH,hsA⟩)
  have hDef : sevenDeficit G H A = (7 - spokes G H p) + ∑ x ∈ U, (7 - spokes G H x) := by
    change (∑ x ∈ A ∩ H, (7 - spokes G H x)) = _
    rw [hSupport, sum_insert hpU]
  change effective G A + bareContacts G (A \ H) s + sevenDeficit G H A +
      2 * (isolates G H).card ≤ 5 * A.card + 26 + 3 * (A ∩ isolates G H).card +
        (if s ∈ isolates G H then 2 else 0) at hMarked
  rw [hA10, hEmpty, hDef, hLow6] at hMarked
  simp at hMarked
  have hEff : 63 ≤ effective G A :=
    effective_floor_at_local_ten c.fourFree c.no14 (TwelveHighUpper.bare_row_independent s) hLocal hA10
  omega
#print axioms rank_eleven_small_hubs_no_ten_six_neighbor
end Erdos151.Order67
