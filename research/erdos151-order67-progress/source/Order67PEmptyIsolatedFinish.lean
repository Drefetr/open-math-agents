import Order67PEmptyTenMixedComplete
import Order67TwelveHighUpperPrivateHolders
import Order67NormalForm

/-! Endgame once the marked effective bound for isolated hubs is available. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem isolated_eight_spoke_near_set_false_with_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum ≤ 13)
    (extra : ℕ) (hExtra : extra ≤ 4) (hExtra13 : G.indepNum = 13 → extra ≤ 2)
    (hCap : ∀ J : Finset (Fin 67), G.IsIndepSet J → u ∉ J → 2 ≤ bareContacts G (J \ H) u →
      effective G J + (bareContacts G (J \ H) u - 2) ≤ 5 * J.card + 3 * (J ∩ H).card + extra)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 17 ≤ 2 * I.card)
    (hRetained : 16 ≤ I.card + bareContacts G (I \ H) u) :
    False := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hJSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  let C := (I \ H).filter (Bare G u)
  have hCsub : C ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hCLost := (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (C ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hCcard : C.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hb := hCap J hJ huJ (by omega)
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hInd := hJ.card_le_indepNum
    have h13 := hExtra13 (by omega)
    omega

open Classical in
theorem isolated_eight_spoke_near_set_false_at_most_thirteen
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum ≤ 13)
    (hCap : ∀ J : Finset (Fin 67), G.IsIndepSet J → u ∉ J → 2 ≤ bareContacts G (J \ H) u →
      effective G J + (bareContacts G (J \ H) u - 2) ≤ 5 * J.card + 3 * (J ∩ H).card + 2)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 17 ≤ 2 * I.card)
    (hRetained : 16 ≤ I.card + bareContacts G (I \ H) u) : False :=
  isolated_eight_spoke_near_set_false_with_cap hG hNo14 hAlpha 2 (by decide) (fun _ => le_rfl)
    hCap hI hSize hWidth hRetained

open Classical in
theorem isolated_eight_spoke_near_set_false
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 13)
    (hCap : ∀ J : Finset (Fin 67), G.IsIndepSet J → u ∉ J → 2 ≤ bareContacts G (J \ H) u →
      effective G J + (bareContacts G (J \ H) u - 2) ≤ 5 * J.card + 3 * (J ∩ H).card + 2)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 17 ≤ 2 * I.card)
    (hRetained : 16 ≤ I.card + bareContacts G (I \ H) u) : False :=
  isolated_eight_spoke_near_set_false_at_most_thirteen hG hNo14 hAlpha.le hCap hI hSize hWidth hRetained

#print axioms isolated_eight_spoke_near_set_false

open Classical in
theorem isolated_eight_spoke_contradiction_of_near_exclusion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hCount : 7 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hNear : ∀ u ∈ H, spokes G H u = 8 → ∀ J : Finset (Fin 67),
      G.IsIndepSet J → 9 ≤ J.card → (J ∩ H).card + 17 ≤ 2 * J.card →
      16 ≤ J.card + bareContacts G (J \ H) u → False) :
    False := by
  let U := H.filter fun y => spokes G H y = 8
  have hUsub : U ⊆ H := filter_subset _ _
  have hUcount : 7 ≤ U.card := hCount
  have hOther : (H \ U).card ≤ 6 := by
    rw [card_sdiff_of_subset hUsub,hH]
    omega
  have hPure (u : Fin 67) (hu : u ∈ U) (x : Fin 67) (hx : x ∈ lows H)
      (hux : G.Adj u x) : Bare G u x := by
    obtain ⟨huH,hu8⟩ := mem_filter.mp hu
    by_contra hBare
    let C := (lows H).filter (Bare G u)
    let I := insert x C
    have hC8 : C.card = 8 := hu8
    have hxC : x ∉ C := fun h => hBare (mem_filter.mp h).2
    have hC : G.IsIndepSet C := by
      intro a ha b hb _ hab
      exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
    have hI : G.IsIndepSet I := indep_insert_of_misses hC fun y hy hxy =>
      (mem_filter.mp hy).2.2 ⟨x,hux.symm,hxy⟩
    have hI9 : I.card = 9 := by
      change (insert x C).card = 9
      rw [card_insert_of_notMem hxC,hC8]
    have hEmpty : I ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => by
      obtain ⟨haI,haH⟩ := mem_inter.mp ha
      rcases mem_insert.mp haI with rfl | haC
      · exact (mem_sdiff.mp hx).2 haH
      · exact (mem_sdiff.mp (mem_filter.mp haC).1).2 haH
    have hSub : C ⊆ (I \ H).filter (Bare G u) := by
      intro y hy
      obtain ⟨hyL,huy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hy,(mem_sdiff.mp hyL).2⟩,huy⟩
    have hr : C.card ≤ bareContacts G (I \ H) u := card_le_card hSub
    exact hNear u huH hu8 I hI
      (by omega) (by rw [hEmpty,hI9]; decide) (by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := by
    intro a ha b hb _ hab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
  have retained (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro y hy
    obtain ⟨hyC,hyJ⟩ := mem_inter.mp hy
    obtain ⟨hyL,huy⟩ := mem_filter.mp hyC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ,(mem_sdiff.mp hyL).2⟩,huy⟩
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hSize,hSafe⟩ => by have := hNo14 S hSafe; omega
  apply TwelveHighUpper.retained_private_holder_contradiction hG hC hC8 (filter_subset _ _)
    hUsub hOther (fun v hv => hIso v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    hPure (fun x _ => degree_le_thirteen_of_no_safe_fourteen hG hNoSafe x) huH
    (fun x hx => (mem_filter.mp hx).2.1)
  · intro J hJ hSize hWidth hKeep
    have := retained J
    exact hNear u huH hu8 J
      hJ (by omega) (by omega) (by omega)
  · intro J hJ hSize hWidth hKeep
    have := retained J
    exact hNear u huH hu8 J
      hJ (by omega) (by omega) (by omega)

#print axioms isolated_eight_spoke_contradiction_of_near_exclusion

open Classical in
theorem isolated_eight_spoke_contradiction_of_marked_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 13)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hCap : ∀ u ∈ H, spokes G H u = 8 → ∀ J : Finset (Fin 67),
      G.IsIndepSet J → u ∉ J → 2 ≤ bareContacts G (J \ H) u →
      effective G J + (bareContacts G (J \ H) u - 2) ≤ 5 * J.card + 3 * (J ∩ H).card + 2) :
    False := by
  apply isolated_eight_spoke_contradiction_of_near_exclusion hG hNo14 hH (by omega) hIso
  intro u hu hu8 J hJ hSize hWidth hRetained
  exact isolated_eight_spoke_near_set_false hG hNo14 hAlpha (hCap u hu hu8)
    hJ hSize hWidth hRetained

#print axioms isolated_eight_spoke_contradiction_of_marked_cap

end Erdos151.Order67.ThirteenHighThirteen
