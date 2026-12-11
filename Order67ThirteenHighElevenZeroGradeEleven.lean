import Order67ThirteenHighElevenIsolatedRawDeficit
import Order67ThirteenHighElevenOneIsolation

/-! Spoke cap at a grade-eleven high when there are no eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_eights_grade_eleven_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (huH : u ∈ H) (hu11 : bareDegree G u = 11) :
    spokes G H u ≤ 4 := by
  by_contra! hLarge
  let B := bareRow G u
  let U := isolates G H
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy
    rw [card_eq_zero.mp hZero] at hx
    exact False.elim (notMem_empty _ hx)
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huU : u ∉ U := by
    intro h
    have h5 := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha huH hu11
    have h8 := (mem_filter.mp h).2
    omega
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvB,hvU⟩ := mem_inter.mp hv
    exact hIso v hvU u huH (mem_filter.mp hvB).2.1.symm
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext v
    simp only [B,bareRow,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hDegree := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hDegree
  have hLoc := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hEff : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLoc hB11
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hB (mem_sdiff.mpr ⟨huH,huB⟩)
  rw [hZero,hB11,hBU,card_empty,if_neg huU,hRet] at hBudget
  have hc5 : spokes G H u = 5 := by
    have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha huH hu11
    omega
  have hδ : sevenDeficit G H B ≤ 2 := by omega
  have hs6 : (B ∩ H).card = 6 := by omega
  have hHi := rank_eleven_isolated_raw_deficit_cap (I := B) c hH hAlpha hIso
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change _ = effective G B + _ at hRaw
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huB⟩)
  have hCenter : bareContacts G B u = 11 := by
    unfold bareContacts
    have he : B.filter (Bare G u) = B := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
    rw [he,hB11]
  rw [show B ∩ isolates G H = ∅ from hBU,card_empty] at hHi
  omega

#print axioms rank_eleven_zero_eights_grade_eleven_spokes_le_four
end Erdos151.Order67
