import Order67ThirteenHighElevenOneLeafNearTen
import Order67ThirteenHighElevenOneLeafPrivate
import Order67ThirteenHighElevenOneGradeElevenLeafReduction
import Order67ThirteenHighElevenOneSmallWCap
import Order67ThirteenHighElevenOneComplete
import Order67ThirteenHighElevenOneTenSixComplete

/-! Composition of the leaf probes and private packing at one isolate. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_one_eight_impossible_of_selected_leaf_xi
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1)
    (hXI : ∀ {p s : Fin 67}, p ∈ H → bareDegree G p = 11 → spokes G H p ≤ 2 →
      (∀ x ∈ H.filter (Bare G p), ¬ (bareDegree G x = 9 ∧ spokes G H x = 7)) →
      s ∈ H.filter (Bare G p) → spokes G H s = 7 → bareDegree G s = 8 →
      ∀ {I : Finset (Fin 67)}, G.IsIndepSet I → I.card = 11 → (I ∩ H).card ≤ 6 →
      4 ≤ bareContacts G (I \ H) s →
      (p ∈ I ∨ ∃ x, x ∈ I ∩ ((H \ insert p (isolates G H)) \ H.filter (Bare G p))) → False) :
    False := by
  have hGrade (p : Fin 67) (hp : p ∈ H) : bareDegree G p ≤ 10 := by
    by_contra! h
    have hUp := (bare_degree_le_independence_number G p).trans_eq hAlpha
    have hp11 : bareDegree G p = 11 := by omega
    obtain ⟨hp2,hNo⟩ := rank_eleven_one_eight_grade_eleven_leaf_reduction c hH hAlpha hOne hp hp11
    have hNoA (x : Fin 67) (hx : x ∈ H.filter (Bare G p)) :
        ¬ (bareDegree G x = 9 ∧ spokes G H x = 7) := fun he => hNo x hx he.1 he.2
    obtain ⟨L,hL,hL6,hLeaf⟩ := rank_eleven_one_eight_no_A_has_six_grade_eight_leaves
      c hH hAlpha hOne hp hp11 hNoA
    obtain ⟨s,hsL⟩ := card_pos.mp (show 0 < L.card by omega)
    have hs := hL hsL
    obtain ⟨hs7,hs8⟩ := hLeaf s hsL
    let W := (H \ insert p (isolates G H)) \ H.filter (Bare G p)
    have hWcap (h2 : spokes G H p = 2) : ∀ x ∈ W, bareDegree G x ≤ 9 :=
      rank_eleven_one_eight_small_W_grade_cap c hH hAlpha hOne hp hp11 (by omega) hNoA
    have hNoXI {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hn : I.card = 11)
        (ht : (I ∩ H).card ≤ 6) (hr : 4 ≤ bareContacts G (I \ H) s) : False := by
      by_cases hSel : p ∈ I ∨ ∃ x, x ∈ I ∩ W
      · exact hXI hp hp11 hp2 hNoA hs hs7 hs8 hI hn ht hr hSel
      · push Not at hSel
        have hDis : Disjoint I W := disjoint_left.mpr fun x hx hw => hSel.2 x (mem_inter.mpr ⟨hx,hw⟩)
        have hsI := TwelveHighUpper.omitted_of_positive_low_contacts hI
          (by omega : 0 < bareContacts G (I \ H) s)
        have hCap := rank_eleven_one_eight_leaf_no_remainder_cap c hH hAlpha hOne hp hp11 hs hsI hI hSel.1 hDis
        have hk := (card_le_card (inter_subset_right : I ∩ isolates G H ⊆ isolates G H)).trans_eq hOne
        have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI
          (ordinary_local_of_maximum_independent hI (hn.trans hAlpha.symm)) hn
        omega
    have hNear9 (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hn : I.card = 9)
        (ht : (I ∩ H).card ≤ 2) (hr : 6 ≤ bareContacts G (I \ H) s) : OrdinaryLocal G I := by
      by_contra hNonlocal
      obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
      have hJ10 : J.card = 10 := by rw [hStep.size,hn]
      have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
      have hWidth := enlargement_chain_high_count (H := H) hChain
      have hR := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) s hStep
      have hJ4 : (J ∩ H).card ≤ 4 := by omega
      have hJ5 : 5 ≤ bareContacts G (J \ H) s := by omega
      have hLoc : OrdinaryLocal G J := by
        by_contra nh
        obtain ⟨K,hK,hNext⟩ := exists_ordinary_enlargement_step hJ nh
        have hK11 : K.card = 11 := by rw [hNext.size,hJ10]
        have hChain : EnlargementChain J K 1 := .step hNext.size hNext.lost (.refl K)
        have hWidth := enlargement_chain_high_count (H := H) hChain
        have hR := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) s hNext
        exact hNoXI hK hK11 (by omega) (by omega)
      exact rank_eleven_one_eight_small_star_leaf_no_local_ten
        c hH hAlpha hOne hp hp11 hp2 hs hs7 hNoA hWcap hJ hJ10 hLoc hJ4 hJ5
    exact rank_eleven_one_eight_small_star_leaf_private_impossible
      c hH hAlpha hOne hp hp11 hp2 hs hs7 hNear9
  have hSp (x : Fin 67) (hx : x ∈ H) (hb : bareDegree G x = 10) : spokes G H x ≤ 5 := by
    have h6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hx hb
    by_contra! h
    exact rank_eleven_one_eight_no_ten_six_of_grade_cap c hH hAlpha hOne hGrade hx hb (by omega)
  exact rank_eleven_one_eight_impossible_of_grade_caps c hH hAlpha hOne hGrade hSp

#print axioms rank_eleven_one_eight_impossible_of_selected_leaf_xi
end Erdos151.Order67
