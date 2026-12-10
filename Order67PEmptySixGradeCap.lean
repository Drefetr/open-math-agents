import Order67PEmptySixMixedTerminal

/-! Global bare-grade cap in the six-hub empty-P branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_bare_grade_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≤ 10 := by
  by_contra! hBig
  have hb : bareDegree G v = 11 := by
    have hLe := (bare_degree_le_independence_number G v).trans_eq hAlpha
    have hNe13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hv
    have hNe12 := noP_six_no_grade_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hv
    omega
  have hv5 : spokes G H v ≤ 5 := by
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hv
    by_contra! h
    have h6 : spokes G H v = 6 := by omega
    exact noP_six_eighter_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hv h6 hb
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hUH : U ⊆ H := filter_subset _ _
  have hU6 : U.card = 6 := hCount
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => by
    have := (mem_filter.mp h).2
    omega⟩
  have hUCap : bareContacts G U v ≤ 1 := by
    by_cases hh : 0 < bareContacts G U v
    swap
    · omega
    obtain ⟨u,hu⟩ := card_pos.mp hh
    obtain ⟨huU,hvu⟩ := mem_filter.mp hu
    have huv : Bare G u v :=
      ⟨hvu.1.symm,fun ⟨y,hyu,hyv⟩ => hvu.2 ⟨y,hyv,hyu⟩⟩
    obtain ⟨J,hJ,_,hvJ,huJ,_,_,_,hk,hBudget⟩ :=
      noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (hUH huU) (mem_filter.mp huU).2 hv huv
    have hDef := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩)
    have h5 : (J ∩ U).card = 5 := by
      change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
      rcases hk with he | he
      · rw [he] at hBudget
        omega
      · exact he
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hU6,h5] at hPart
    have hSub : U.filter (Bare G v) ⊆ U \ J := fun x hx =>
      mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun hxJ =>
        hJ hvJ hxJ (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1⟩
    exact (card_le_card hSub).trans (by omega)
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,hU6]
  have hXCap := card_le_card (show X.filter (Bare G v) ⊆ X.erase v from fun x hx =>
    mem_erase.mpr ⟨(mem_filter.mp hx).2.1.ne.symm,(mem_filter.mp hx).1⟩)
  rw [card_erase_of_mem hvX,hX7] at hXCap
  change bareContacts G X v ≤ 7 - 1 at hXCap
  have hSplit := bareContacts_partition (G := G) (I := H) (H := U) v
  rw [inter_eq_right.mpr hUH] at hSplit
  change bareContacts G X v + bareContacts G U v = bareContacts G H v at hSplit
  obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) v
  have hv4 : 4 ≤ spokes G H v := by omega
  have hvExact : spokes G H v = 5 := by
    by_contra! hn
    have hEq : spokes G H v = 4 := by omega
    have hU1 : 0 < bareContacts G U v := by omega
    obtain ⟨u,hu⟩ := card_pos.mp hU1
    obtain ⟨huU,hvu⟩ := mem_filter.mp hu
    have huv : Bare G u v :=
      ⟨hvu.1.symm,fun ⟨y,hyu,hyv⟩ => hvu.2 ⟨y,hyv,hyu⟩⟩
    obtain ⟨J,_,_,hvJ,_,_,_,_,hk,hBudget⟩ :=
      noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        (hUH huU) (mem_filter.mp huU).2 hv huv
    have hDef := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩)
    rcases hk with h | h <;> omega
  let A := bareRow G v
  have hA : A.card = 11 := (bare_row_card v).trans hb
  change (A ∩ H).card + spokes G H v = bareDegree G v at hc
  obtain ⟨J,m,hJ,hLocal,hChain⟩ :=
    exists_ordinary_local_after_enlargements (bare_row_independent (G := G) v)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) v
  have hR : 5 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC : C.card = 5 := by change (A \ H).card = 5; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hvJ := omitted_of_positive_low_contacts hJ (show 0 < r by omega)
  have hEq : A ∩ U = U.filter (Bare G v) := by
    ext x
    simp [A,bareRow,and_comm]
  have hK : (J ∩ U).card ≤ 1 + 2 * m := by
    have hSub : J ∩ U ⊆ (A ∩ U) ∪ (J \ A) := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA,hxU⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hxJ,hxA⟩)
    have hLe := (card_le_card hSub).trans (card_union_le _ _)
    rw [hEq] at hLe
    change (J ∩ U).card ≤ bareContacts G U v + (J \ A).card at hLe
    omega
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 6 + r ≤ 5 * J.card + 26 + 2 * (J ∩ U).card := by
    have hh := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hv (by omega : spokes G H v ≠ 8) hvJ hf
    change f + U.card + r + _ + _ ≤ 5 * J.card + 26 + 2 * (J ∩ U).card at hh
    omega
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hh := hMark 74 (effective_floor_at_local_eleven hG hNo14 hJ hLocal h)
    omega
  · have hh := hMark 84 (effective_floor_at_local_twelve hG hNo14 hJ hLocal h)
    omega
  · have hh := hMark 95 (effective_floor_at_independent_thirteen hNo14 hJ h)
    omega

#print axioms noP_six_bare_grade_le_ten
end Erdos151.Order67.ThirteenHighThirteen
