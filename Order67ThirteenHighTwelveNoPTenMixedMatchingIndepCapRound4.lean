import Order67ThirteenHighTwelveNoPTenMixedFourMatchingRound4
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_matching_indep_cap_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hJ : G.IsIndepSet J) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let L := X.biUnion (fun p => U.filter (Bare G p))
    let M := U \ L
    (J ∩ M).card ≤ 2 := by
  intro U X L M
  have hMatch := rank_twelve_no_p_ten_mixed_four_matching_round4 ctx hH hAlpha hP h10
  change M.card = 4 ∧ _ at hMatch
  let f : Fin 67 → Fin 67 := fun x => if hx : x ∈ M then Classical.choose (hMatch.2 x hx) else x
  have hf (x : Fin 67) (hx : x ∈ M) : f x ∈ M ∧ Bare G x (f x) := by
    simp only [f, dif_pos hx]
    exact (Classical.choose_spec (hMatch.2 x hx)).1
  have hInj : Set.InjOn f ↑(J ∩ M) := by
    intro a ha b hb he
    have haM := (mem_inter.mp ha).2
    have hbM := (mem_inter.mp hb).2
    have hfa := hf a haM
    have hfb := hf b hbM
    have hh := (hMatch.2 (f a) hfa.1).unique
      ⟨haM,flipBare hfa.2⟩
      ⟨hbM,by rw [he]; exact flipBare hfb.2⟩
    exact hh
  have hMap : ∀ x ∈ J ∩ M, f x ∈ M \ J := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxM := (mem_inter.mp hx).2
    have hh := hf x hxM
    refine mem_sdiff.mpr ⟨hh.1,?_⟩
    intro hfJ
    exact hJ hxJ hfJ hh.2.1.ne hh.2.1
  have hCard := card_le_card_of_injOn f hMap hInj
  have hSplit := card_sdiff_add_card_inter M J
  have hComm : M ∩ J = J ∩ M := inter_comm M J
  rw [hComm] at hSplit
  omega
#print axioms rank_twelve_no_p_ten_mixed_matching_indep_cap_round4
end Erdos151.Order67
