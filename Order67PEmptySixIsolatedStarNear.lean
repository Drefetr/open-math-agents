import Order67PEmptySixIsolatedGradeTen

/-! A degree-ten star excludes all near-hub enlargements. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_isolated_four_spoke_star
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    {v : Fin 67} (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv4 : spokes G H v = 4) :
    let U := H.filter fun x => spokes G H x = 8
    (∀ x ∈ (H \ U).erase v, Bare G v x) ∧
      (∀ x ∈ H, x ≠ v → bareDegree G x ≤ 8) := by
  intro U
  let X := H \ U
  let A := bareRow G v
  have hUH : U ⊆ H := filter_subset _ _
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,show U.card = 6 from hCount]
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => by
    have he := (mem_filter.mp h).2
    omega⟩
  have hSub : A ∩ H ⊆ X.erase v := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    have hvx := (mem_filter.mp hxA).2
    refine mem_erase.mpr ⟨hvx.1.ne.symm,mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxU
    exact hIso x hxH (mem_filter.mp hxU).2 v hv hvx.1.symm
  have hRow : A ∩ H = X.erase v := by
    apply eq_of_subset_of_card_le hSub
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at hc
    rw [card_erase_of_mem hvX,hX7]
    omega
  have hEdge (x : Fin 67) (hx : x ∈ X.erase v) : Bare G v x := by
    have hxA : x ∈ A := (mem_inter.mp (hRow.symm ▸ hx)).1
    exact (mem_filter.mp hxA).2
  refine ⟨hEdge,?_⟩
  intro x hxH hxv
  obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
  by_cases hxU : x ∈ U
  · have hx8 := (mem_filter.mp hxU).2
    have hZero : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun y hy =>
        hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    omega
  have hxX : x ∈ X.erase v := mem_erase.mpr ⟨hxv,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
  have hxA : x ∈ A := (mem_inter.mp (hRow.symm ▸ hxX)).1
  have hCap : bareContacts G H x ≤ 1 := by
    have hOnly : H.filter (Bare G x) ⊆ {v} := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_contra hyv
      have hyv' : y ≠ v := fun he => hyv (mem_singleton.mpr he)
      have hyU : y ∉ U := fun hh => hIso y hyH (mem_filter.mp hh).2 x hxH hxy.1.symm
      have hyA : y ∈ A := (mem_inter.mp (hRow.symm ▸
        mem_erase.mpr ⟨hyv',mem_sdiff.mpr ⟨hyH,hyU⟩⟩)).1
      exact (bare_row_independent (G := G) v) hxA hyA hxy.1.ne hxy.1
    simpa [bareContacts] using card_le_card hOnly
  have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
  have hs := hSpokes x hxH
  omega

#print axioms noP_six_isolated_four_spoke_star


open Classical in
theorem noP_six_isolated_star_near_false
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8) (hAlpha : G.indepNum = 13)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv4 : spokes G H v = 4)
    (hI : G.IsIndepSet I) (hn : 9 ≤ I.card)
    (ht : (I ∩ H).card + 16 ≤ 2 * I.card)
    (hr : 16 ≤ I.card + bareContacts G (I \ H) u) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨hEdge,hGrades⟩ := noP_six_isolated_four_spoke_star hH hCount hSpokes hIso hv hv10 hv4
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G u)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  let S := J ∩ H
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card + _ ≤ (I ∩ H).card + 2 * m at hWidth
  have hSumL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hSumL
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ J, bareDegree G x at hRaw
  have hBound : ((∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card) ∨
      ((∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card + 2 ∧ S.card ≤ 7) := by
    by_cases hvJ : v ∈ J
    · right
      have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
      have hSpos : 0 < S.card := card_pos.mpr ⟨v,hvS⟩
      have hWidthS : S.card ≤ 7 := by
        have hSub : S ⊆ insert v U := by
          intro x hx
          obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
          by_cases hxv : x = v
          · exact mem_insert.mpr (Or.inl hxv)
          · apply mem_insert_of_mem
            by_contra hxU
            have hxE := hEdge x (mem_erase.mpr ⟨hxv,mem_sdiff.mpr ⟨hxH,hxU⟩⟩)
            exact hJ hvJ hxJ (fun he => hxv he.symm) hxE.1
        have hLe := (card_le_card hSub).trans (card_insert_le _ _)
        have hU6 : U.card = 6 := hCount
        omega
      have hSum := sum_le_sum (s := S.erase v) fun x hx =>
        hGrades x (mem_inter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
      rw [sum_const,smul_eq_mul,card_erase_of_mem hvS] at hSum
      have hE := sum_erase_add S (bareDegree G) hvS
      change (∑ x ∈ S.erase v, bareDegree G x) ≤ (S.card - 1) * 8 at hSum
      change (∑ x ∈ S.erase v, bareDegree G x) + bareDegree G v = ∑ x ∈ S, bareDegree G x at hE
      rw [hv10] at hE
      omega
    · left
      have hSum := sum_le_sum (s := S) fun x hx =>
        hGrades x (mem_inter.mp hx).2 (fun he => hvJ (he ▸ (mem_inter.mp hx).1))
      rw [sum_const,smul_eq_mul] at hSum
      omega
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
    omega

#print axioms noP_six_isolated_star_near_false
end Erdos151.Order67.ThirteenHighThirteen
