import Order67TwelveHighTenSixBudget
import Order67ElevenHighTenRetainedDegree
import Order67PrivateGroups
import Order67AtMostFiveHighCommon

/-! The five-spoke branch at ordinary independence ten with twelve highs. -/

/- Ordinary low degrees of the high spokes of a bare nine-neighborhood. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split step_high_bound
  low_bare_contacts_after_enlargement center_omitted_of_positive_low_bare_contacts
  tenExtraNeighbors ten_bare_row_with_extras ten_bare_union_low_extras_width
  ten_extra_neighbor_partition ten_extra_low_neighbor_partition ten_extra_pair_independent)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.degree_le_thirteen (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.many.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)

open Classical in
theorem extras_triangle_free (hK4 : G.CliqueFree 4) {u : Fin 67}
    {X : Finset (Fin 67)} (hX : X ⊆ tenExtraNeighbors G u) :
    G.CliqueFreeOn (X : Set (Fin 67)) 3 := by
  intro T hTX hTri
  exact hK4 _ (hTri.insert (a := u) fun v hv =>
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hX (hTX hv))).1)

open Classical in
theorem extras_card_le_two_of_no_pair {X : Finset (Fin 67)} {u : Fin 67}
    (hK4 : G.CliqueFree 4) (hX : X ⊆ tenExtraNeighbors G u)
    (hNoPair : ∀ T ⊆ X, G.IsIndepSet T → T.card ≤ 1) : X.card ≤ 2 := by
  have hClique : G.IsClique (X : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMiss
    have hBound := hNoPair {x, y} (insert_subset hx (singleton_subset_iff.mpr hy))
      (ten_extra_pair_independent hMiss)
    simp [hne] at hBound
  by_contra! hLarge
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
  exact extras_triangle_free hK4 hX (coe_subset.mpr hT) ⟨hClique.subset (coe_subset.mpr hT), hc⟩

open Classical in
theorem Context.five_grade_eight_degree_le_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    (hEight : bareDegree G u = 8) : G.degree u ≤ 10 := by
  have hExtra : (tenExtraNeighbors G u).card ≤ 2 := by
    apply extras_card_le_two_of_no_pair c.many.fourFree (Subset.rfl)
    intro T hT hInd
    by_contra! hLarge
    obtain ⟨X, hXT, hX2⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    obtain ⟨hI, hSize, huI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXT.trans hT) (hInd.mono (coe_subset.mpr hXT))
    exact c.five_no_ten_retaining_eight hSpokes hI (by omega) (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  have hDegrees := ten_extra_neighbor_partition (G := G) u
  omega

open Classical in
private theorem Context.five_local_nine_of_retains_five_lows (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H)
    (hKeep : 5 ≤ bareContacts G (I \ H) u) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
  have hRetained := low_bare_contacts_after_enlargement (H := H) u hStep
  have huJ := center_omitted_of_positive_low_bare_contacts hJ
    (show 0 < bareContacts G (J \ H) u by omega)
  have hWidth := (c.five_ten_width hSpokes hJ hJ10).1
  have hCap := c.marked_ten_budget hSpokes (by decide) hJ hJ10 (mem_sdiff.mpr ⟨hu, huJ⟩)
  omega

open Classical in
theorem Context.five_spoke_high_ordinary_low_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    (hs : spokes G H u = 5) {k : Nat} (hk : bareContacts G H u = k + 1) :
    ordinaryContacts G (lows H) u + 2 * k ≤ 10 + (if bareDegree G u = 9 then 1 else 0) := by
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hb := c.five_grade_le_nine hSpokes u
  have hEq : bareDegree G u = 6 + k := by omega
  by_cases h9 : bareDegree G u = 9
  · obtain ⟨_, hPure⟩ := c.five_grade_nine_pure hSpokes hu h9
    have hLow : ordinaryContacts G (lows H) u = spokes G H u := by
      change ((lows H).filter (G.Adj u)).card = ((lows H).filter (Bare G u)).card
      congr 1
      ext v
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨hPure v, fun h => h.1⟩
    rw [if_pos h9, hLow]
    omega
  rw [if_neg h9, add_zero]
  let E := tenExtraNeighbors G u ∩ lows H
  have hLow : spokes G H u + E.card = ordinaryContacts G (lows H) u :=
    ten_extra_low_neighbor_partition u
  have hSub (T : Finset (Fin 67)) (hTE : T ⊆ E) (hInd : G.IsIndepSet T) :
      T.card ≤ 2 - k := by
    by_contra! hLarge
    obtain ⟨X, hXT, hSize⟩ := exists_subset_card_eq (show 3 - k ≤ T.card by omega)
    have hXE := hXT.trans hTE
    let I := (univ.filter (Bare G u)) ∪ X
    obtain ⟨hI, hCard, huI, hLowKeep, hKeep, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXE.trans inter_subset_left) (hInd.mono (coe_subset.mpr hXT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + X.card at hCard
    change bareContacts G I u = bareDegree G u at hKeep
    have hI9 : I.card = 9 := by omega
    have hWidth : (I ∩ H).card = bareContacts G H u :=
      ten_bare_union_low_extras_width u (hXE.trans inter_subset_right)
    have hLocal := c.five_local_nine_of_retains_five_lows hSpokes hI hI9 hu (by rw [hLowKeep, hs])
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
      (fun v _ => c.five_grade_le_nine hSpokes v)
    have hPart := card_sdiff_add_card_inter I H
    omega
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hCases with h0 | h1 | h2
  · have hE := triangleFree_independentTwo_card_le_five
      (extras_triangle_free c.many.fourFree (show E ⊆ tenExtraNeighbors G u from inter_subset_left))
      (fun T hT hInd => (hSub T hT hInd).trans (by omega))
    omega
  · have hE := extras_card_le_two_of_no_pair c.many.fourFree
      (show E ⊆ tenExtraNeighbors G u from inter_subset_left) (fun T hT hInd => by
        have := hSub T hT hInd
        omega)
    omega
  · by_contra! hBig
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < E.card by omega)
    have hOne := hSub {v} (singleton_subset_iff.mpr hv) (by simp)
    simp at hOne
    omega

open Classical in
theorem Context.five_spoke_upper_ordinary_low_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    {k : Nat} (hk : bareContacts G H u = k + 1) :
    ordinaryContacts G (lows H) u + 2 * k ≤ 10 + 3 * (5 - spokes G H u) +
      (if bareDegree G u = 9 then 1 else 0) := by
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hGrade := c.five_grade_le_nine hSpokes u
  have hSpoke := hSpokes u hu
  have hOrd := ordinary_degree_high_low_partition G H u
  change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hOrd
  have hContact : bareContacts G H u ≤ ordinaryContacts G H u :=
    card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
  have hDeg := c.degree_le_thirteen u
  by_cases hFive : spokes G H u = 5
  · simpa [hFive] using c.five_spoke_high_ordinary_low_cap hSpokes hu hFive hk
  by_cases hFour : spokes G H u = 4
  · by_cases hSmall : k ≤ 1
    · omega
    by_cases hSeven : k = 2
    · let E := tenExtraNeighbors G u ∩ lows H
      have hExtra : E.card ≤ 5 := by
        apply triangleFree_independentTwo_card_le_five
          (extras_triangle_free c.many.fourFree (show E ⊆ tenExtraNeighbors G u from inter_subset_left))
        intro T hTE hInd
        by_contra! hLarge
        obtain ⟨X, hXT, hX3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
        have hXE := hXT.trans hTE
        let I := (univ.filter (Bare G u)) ∪ X
        obtain ⟨hI, hSize, _, _, _, _⟩ := ten_bare_row_with_extras (H := H) u
          (hXE.trans inter_subset_left) (hInd.mono (coe_subset.mpr hXT))
        change G.IsIndepSet I at hI
        have hWidth : (I ∩ H).card = bareContacts G H u :=
          ten_bare_union_low_extras_width u (hXE.trans inter_subset_right)
        have hI10 : I.card = 10 := by
          change I.card = bareDegree G u + X.card at hSize
          omega
        have := (c.five_ten_width hSpokes hI hI10).1
        omega
      have hLow : spokes G H u + E.card = ordinaryContacts G (lows H) u :=
        ten_extra_low_neighbor_partition u
      omega
    by_cases hEight : k = 3
    · have hDegTen := c.five_grade_eight_degree_le_ten hSpokes hu (by omega)
      omega
    · have hNine : bareDegree G u = 9 := by omega
      obtain ⟨_, hPure⟩ := c.five_grade_nine_pure hSpokes hu hNine
      have hDegree : G.degree u = bareDegree G u := by
        rw [← G.card_neighborFinset_eq_degree]
        change (G.neighborFinset u).card = (univ.filter (Bare G u)).card
        congr 1
        ext v
        simpa using (show G.Adj u v ↔ Bare G u v from ⟨hPure v, fun h => h.1⟩)
      rw [if_pos hNine]
      omega
  split <;> omega

#print axioms Context.five_spoke_upper_ordinary_low_cap

end Erdos151.Order67.TwelveHighTen

/- The bare degree-nine exclusion when every high has at most five spokes. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows spokes effective)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_high_contacts_around_row {I : Finset (Fin 67)} {u v : Fin 67}
    (hI : G.IsIndepSet I) (hV : v ∈ I) (hU : u ∈ H) (hUV : Bare G u v) :
    bareContacts G H v = bareContacts G ((H \ I).erase u) v + 1 := by
  have hVU : Bare G v u := ⟨hUV.1.symm, fun ⟨x, hxv, hxu⟩ => hUV.2 ⟨x, hxu, hxv⟩⟩
  have hEq : H.filter (Bare G v) = insert u (((H \ I).erase u).filter (Bare G v)) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
      by_cases heq : w = u
      · exact mem_insert.mpr (Or.inl heq)
      · have hwI : w ∉ I := fun hwI => hI hV hwI hvw.1.ne hvw.1
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨heq, mem_sdiff.mpr ⟨hwH, hwI⟩⟩, hvw⟩)
    · intro hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_filter.mpr ⟨hU, hVU⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hw).1)).1, (mem_filter.mp hw).2⟩
  change (H.filter (Bare G v)).card = _
  rw [hEq, card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)]
  rfl

open Classical in
theorem Context.five_grade_le_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) (u : Fin 67) : bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hNine : bareDegree G u = 9 := by have := c.five_grade_le_nine hSpokes u; omega
  have hu : u ∈ H := by
    by_contra hNot
    have := c.many.lowGrade u hNot
    omega
  let I := bareRow G u
  let S := I ∩ H
  let L := I \ H
  let W := (H \ I).erase u
  let P := S.filter fun v => bareDegree G v = 9
  let δ := spokeDeficit G H I 5
  let F := markedShortage G H I u
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI9 : I.card = 9 := hNine
  have hOld (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun h => G.irrefl (hOld u h).1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hIC : bareContacts G I u = 9 := by
    change (I.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hI9]
  have hL : L.card = spokes G H u := by
    have hCut : S.card + spokes G H u = bareDegree G u :=
      (bare_row_cut (G := G) (H := H) u).1
    have hPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
    omega
  have hQ : bareContacts G L u = spokes G H u := by
    change (L.filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1), hL]
  have hPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHigh : (H \ I).card + S.card = 12 := by
    rw [show S = H ∩ I from inter_comm _ _, card_sdiff_add_card_inter, c.twelve]
  have hW : W.card = (H \ I).card - 1 := card_erase_of_mem huOut
  have hLocal : OrdinaryLocal G I := (c.five_grade_nine_pure hSpokes hu hNine).1
  have hFloor : 52 ≤ effective G I :=
    effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
  have hMark := c.marked_budget hSpokes (by decide) hI huOut
  change effective G I + bareContacts G L u + 2 * S.card + δ + F ≤ 5 * I.card + 24 at hMark
  have hPure (v : Fin 67) (hv : v ∈ P) : ∀ x, G.Adj v x → Bare G v x :=
    (c.five_grade_nine_pure hSpokes (mem_inter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2).2
  have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal
    ((filter_subset _ _).trans (show S ⊆ I from inter_subset_left)) hPure
  have hRetain : spokes G H u ≤ (L.filter (G.Adj u)).card := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1), hL]
  have hOrdLow := ordinary_low_contacts_lower_bound hI hLocal.1
    (fun v _ => c.degree_le_thirteen v) hu huI hRetain hPrivate
  change 134 + 15 * S.card + P.card + spokes G H u ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * I.card + 2 * H.card at hOrdLow
  rw [c.twelve] at hOrdLow
  have hRow (v : Fin 67) (hv : v ∈ S) :
      ordinaryContacts G (lows H) v + 2 * bareContacts G W v ≤
        10 + 3 * (5 - spokes G H v) + (if bareDegree G v = 9 then 1 else 0) := by
    exact c.five_spoke_upper_ordinary_low_cap hSpokes (mem_inter.mp hv).2
      (bare_high_contacts_around_row hI (mem_inter.mp hv).1 hu (hOld v (mem_inter.mp hv).1))
  have hSum := sum_le_sum hRow
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  change (∑ v ∈ S, ordinaryContacts G (lows H) v) + 2 * ∑ v ∈ S, bareContacts G W v ≤
    S.card * 10 + 3 * δ + P.card at hSum
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
  rw [sum_bareContacts_comm W S] at hDemand
  change (∑ v ∈ S, bareContacts G W v) + F = 2 * W.card + _ at hDemand
  have hSpokesU := hSpokes u hu
  have hS4 : S.card = 4 := by omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hExcess := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hRawPart := c.many.raw_partition_bound I
  change _ ≤ 5 * L.card + ∑ v ∈ S, bareDegree G v at hRawPart
  have hGradeLoss : (∑ v ∈ S, (9 - bareDegree G v)) + ∑ v ∈ S, bareDegree G v = 9 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (9 : Nat) := sum_congr rfl fun v _ =>
        Nat.sub_add_cancel (c.five_grade_le_nine hSpokes v)
      _ = _ := by simp [Nat.mul_comm]
  have hDegree (v : Fin 67) (hv : v ∈ S) :
      G.degree v ≤ 8 + 3 * (9 - bareDegree G v) + (if bareDegree G v = 9 then 1 else 0) := by
    by_cases hb : bareDegree G v = 9
    · have hvP : v ∈ P := mem_filter.mpr ⟨hv, hb⟩
      have hEqual : G.degree v = bareDegree G v := by
        rw [← G.card_neighborFinset_eq_degree]
        change (G.neighborFinset v).card = (univ.filter (Bare G v)).card
        congr 1
        ext w
        simpa using (show G.Adj v w ↔ Bare G v w from ⟨hPure v hvP w, fun h => h.1⟩)
      simp [hb, hEqual]
    rw [if_neg hb, add_zero]
    have hB := c.five_grade_le_nine hSpokes v
    by_cases hb8 : bareDegree G v = 8
    · have := c.five_grade_eight_degree_le_ten hSpokes (mem_inter.mp hv).2 hb8
      omega
    · have := c.degree_le_thirteen v
      omega
  have hOrdHigh := sum_le_sum hDegree
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hOrdHigh
  change (∑ v ∈ S, G.degree v) ≤ S.card * 8 + 3 * ∑ v ∈ S, (9 - bareDegree G v) + P.card at hOrdHigh
  have hOrdTotal := ordinary_private_card_add_degree_sum hI hLocal.1
  have hOrdMark : 7 ≤ (I.filter (G.Adj u)).card - 2 := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hI9]
  have hOrdExcess := single_le_sum (s := univ \ I) (f := fun v => (I.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hOrdLowCap : (∑ v ∈ L, G.degree v) ≤ 13 * L.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := L) (fun v _ => c.degree_le_thirteen v)
  have hOrdPartition := sum_sdiff (f := fun v => G.degree v) (show S ⊆ I from inter_subset_left)
  have hDiff : I \ S = L := by
    simp [S, L]
  rw [hDiff] at hOrdPartition
  change (∑ v ∈ L, G.degree v) + (∑ v ∈ S, G.degree v) = _ at hOrdPartition
  have haK : effective G I = ∑ y ∈ univ \ I, min (bareContacts G I y) 2 := rfl
  have heh : (S.filter fun v => bareDegree G v = 9).card = P.card := rfl
  have hf5 : (L.filter (G.Adj u)).card = 5 := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1), hL]
    omega
  have hr9 : (I.filter (G.Adj u)).card = 9 := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hI9]
  omega

#print axioms Context.five_grade_le_eight

end Erdos151.Order67.TwelveHighTen

/- Retained eight-neighborhood geometry after the grade-nine exclusion. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.five_ten_width_eq_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) : (I ∩ H).card = 5 := by
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 8) c.many.lowGrade
    (fun v _ => c.five_grade_le_eight hSpokes v)
  have hFloor := c.local_ten_floor hI hI10
  have hThrough := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hThrough
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := (c.five_ten_width hSpokes hI hI10).2
  omega

open Classical in
theorem Context.five_ten_no_two_retained_lows (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H)
    (hRetain : 2 ≤ bareContacts G (I \ H) u) : False := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI
    (show 0 < bareContacts G (I \ H) u by omega)
  have hWidth := c.five_ten_width_eq_five hSpokes hI hI10
  have hCap := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  omega

open Classical in
theorem Context.five_nine_local_of_three_retained_lows (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H)
    (hRetain : 3 ≤ bareContacts G (I \ H) u) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
  have hKeep := ElevenHighThirteen.low_bare_contacts_after_enlargement (H := H) u hStep
  exact c.five_ten_no_two_retained_lows hSpokes hJ hJ10 hu (by omega)

open Classical in
theorem Context.five_maximum_has_two_eight_fives (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    2 ≤ ((I ∩ H).filter fun v => bareDegree G v = 8 ∧ spokes G H v = 5).card := by
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 8 ∧ spokes G H v = 5
  have hS5 : S.card = 5 := c.five_ten_width_eq_five hSpokes hI hI10
  have hHpart := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hHpart
  change (H \ I).card + S.card = 12 at hHpart
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (H \ I).card by omega)
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 hu
  change 63 + _ + 2 * S.card + spokeDeficit G H I 5 + _ ≤ 74 at hMark
  have hRaw := c.many.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hEffective := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEffective
  have hFloor := c.local_ten_floor hI hI10
  have hEach (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v ≤ 7 + (if v ∈ T then 1 else 0) + (5 - spokes G H v) := by
    have hTop := c.five_grade_le_eight hSpokes v
    have hs := hSpokes v (mem_inter.mp hv).2
    by_cases hType : bareDegree G v = 8 ∧ spokes G H v = 5
    · have hvT : v ∈ T := mem_filter.mpr ⟨hv, hType⟩
      simp [hvT, hType.1, hType.2]
    · have hvT : v ∉ T := fun h => hType (mem_filter.mp h).2
      rw [if_neg hvT, add_zero]
      by_cases hB : bareDegree G v = 8
      · have hC : spokes G H v ≠ 5 := fun h => hType ⟨hB, h⟩
        omega
      · omega
  have hBound := sum_le_sum hEach
  have hT : S.filter (· ∈ T) = T := by ext v; exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, hT] at hBound
  simp only [sum_const, smul_eq_mul, mul_one] at hBound
  change _ ≤ S.card * 7 + T.card + spokeDeficit G H I 5 at hBound
  change 2 ≤ T.card
  omega

open Classical in
theorem Context.five_grade_eight_five_spoke_dominates (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) :
    (∀ x ∉ bareRow G u, ∃ v ∈ bareRow G u, G.Adj x v) ∧
      (∀ x, G.Adj u x → Bare G u x) := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB8 : B.card = 8 := hb
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u :=
    (bare_row_cut (G := G) (H := H) u).1
  have hBH3 : (B ∩ H).card = 3 := by omega
  have hPart := card_sdiff_add_card_inter B H
  have hDom : ∀ x ∉ B, ∃ v ∈ B, G.Adj x v := by
    intro x hx
    by_contra! hMiss
    let I := insert x B
    have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
    have hI9 : I.card = 9 := by change (insert x B).card = 9; rw [card_insert_of_notMem hx, hB8]
    have hWidth : (I ∩ H).card ≤ 4 := by
      have hSub : I ∩ H ⊆ insert x (B ∩ H) := by
        intro v hv
        rcases mem_insert.mp (mem_inter.mp hv).1 with rfl | hvB
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvB, (mem_inter.mp hv).2⟩)
      exact (card_le_card hSub).trans ((card_insert_le _ _).trans (by omega))
    have hKeep : B.card ≤ bareContacts G I u := card_le_card (fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem hv, (mem_filter.mp hv).2⟩)
    have hLow : (B \ H).card ≤ bareContacts G (I \ H) u := card_le_card (fun v hv =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩,
        (mem_filter.mp (mem_sdiff.mp hv).1).2⟩)
    have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI
      (show 0 < bareContacts G (I \ H) u by omega)
    have hLocal := c.five_nine_local_of_three_retained_lows hSpokes hI hI9 hu (by omega)
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    have hEffective := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEffective
    have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hCap := independent_bare_sum_high_low_cap (I := I) (r := 8) c.many.lowGrade
      (fun v _ => c.five_grade_le_eight hSpokes v)
    have hIpart := card_sdiff_add_card_inter I H
    omega
  refine ⟨hDom, ?_⟩
  intro x hx
  by_contra hNot
  obtain ⟨v, hv, hxv⟩ := hDom x (fun h => hNot (mem_filter.mp h).2)
  exact (mem_filter.mp hv).2.2 ⟨x, hx.symm, hxv⟩

#print axioms Context.five_maximum_has_two_eight_fives
#print axioms Context.five_grade_eight_five_spoke_dominates

end Erdos151.Order67.TwelveHighTen

/- Private-pair and private-triple restrictions near a five-spoke bare eight. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (swap_two)
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.five_private_swap_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a x y : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) (ha : a ∈ bareRow G u)
    (hx : OrdinaryPrivateAt G (bareRow G u) a x) (hy : OrdinaryPrivateAt G (bareRow G u) a y)
    (hne : x ≠ y) (hMiss : ¬ G.Adj x y) :
    let I := insert x (insert y ((bareRow G u).erase a))
    4 ≤ (I ∩ H).card ∧ 57 ≤ ∑ v ∈ I, bareDegree G v ∧
      ((I ∩ H).card = 4 → ∀ v ∈ I ∩ H, bareDegree G v = 8) := by
  let B := bareRow G u
  let I := insert x (insert y (B.erase a))
  have hB8 : B.card = 8 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨hI, hSize⟩ := swap_two hB ha hx hy hne hMiss
  change G.IsIndepSet I at hI
  change I.card = B.card + 1 at hSize
  have hI9 : I.card = 9 := by omega
  have hBH : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hPartB := card_sdiff_add_card_inter B H
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hRemain : B.erase a ⊆ I := fun v hv => mem_insert_of_mem (mem_insert_of_mem hv)
  have hSeven : 7 ≤ bareContacts G I u := by
    have hCap : (B.erase a).card ≤ bareContacts G I u :=
      card_le_card (fun v hv => mem_filter.mpr ⟨hRemain hv, hOld v (mem_of_mem_erase hv)⟩)
    rw [card_erase_of_mem ha, hB8] at hCap
    omega
  have hLow : 4 ≤ bareContacts G (I \ H) u := by
    have hSub : (B \ H).erase a ⊆ (I \ H).filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hRemain (mem_erase.mpr
        ⟨ne_of_mem_erase hv, (mem_sdiff.mp (mem_of_mem_erase hv)).1⟩),
        (mem_sdiff.mp (mem_of_mem_erase hv)).2⟩, hOld v (mem_sdiff.mp (mem_of_mem_erase hv)).1⟩
    have hNeed := card_le_card hSub
    have hErase := pred_card_le_card_erase (a := a) (s := B \ H)
    change ((B \ H).erase a).card ≤ bareContacts G (I \ H) u at hNeed
    omega
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI
    (show 0 < bareContacts G (I \ H) u by omega)
  have hLocal := c.five_nine_local_of_three_retained_lows hSpokes hI hI9 hu (by omega)
  have hFloor : 52 ≤ effective G I :=
    effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
  have hEff := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEff
  have hCenter := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hRaw : 57 ≤ ∑ v ∈ I, bareDegree G v := by omega
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 8) c.many.lowGrade
    (fun v _ => c.five_grade_le_eight hSpokes v)
  have hPart := card_sdiff_add_card_inter I H
  have hWidth : 4 ≤ (I ∩ H).card := by omega
  refine ⟨hWidth, hRaw, ?_⟩
  intro hFour v hv
  have hBounds (w : Fin 67) (hw : w ∈ I ∩ H) : bareDegree G w ≤ 8 := c.five_grade_le_eight hSpokes w
  have hHighUpper := sum_le_sum hBounds
  rw [sum_const, smul_eq_mul, hFour] at hHighUpper
  have hThrough := c.many.raw_partition_bound I
  have hEqual : (∑ w ∈ I ∩ H, bareDegree G w) = ∑ _w ∈ I ∩ H, (8 : Nat) := by
    rw [sum_const, smul_eq_mul, hFour]
    omega
  exact (sum_eq_sum_iff_of_le hBounds).mp hEqual v hv

open Classical in
theorem Context.five_no_private_triple (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) (ha : a ∈ bareRow G u)
    {T : Finset (Fin 67)} (hT3 : T.card = 3) (hPrivate : ∀ x ∈ T, OrdinaryPrivateAt G (bareRow G u) a x)
    (hInd : G.IsIndepSet T) : False := by
  let B := bareRow G u
  let I := B.erase a ∪ T
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB8 : B.card = 8 := hb
  have hI : G.IsIndepSet I := by
    intro x hx y hy hne hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hB (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne hEdge
    · exact (hPrivate y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
    · exact (hPrivate x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
    · exact hInd hx hy hne hEdge
  have hDis : Disjoint (B.erase a) T := Finset.disjoint_left.mpr fun x hx hXT =>
    (hPrivate x hXT).1 (mem_of_mem_erase hx)
  have hI10 : I.card = 10 := by
    change (B.erase a ∪ T).card = 10
    rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hB8, hT3]
  have hH : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hPart := card_sdiff_add_card_inter B H
  have hSub : (B \ H).erase a ⊆ (I \ H).filter (Bare G u) := fun v hv => by
    obtain ⟨hne, hvL⟩ := mem_erase.mp hv
    obtain ⟨hvB, hvH⟩ := mem_sdiff.mp hvL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hne, hvB⟩), hvH⟩,
      (mem_filter.mp hvB).2⟩
  have hKeep : ((B \ H).erase a).card ≤ bareContacts G (I \ H) u := card_le_card hSub
  have hErase := pred_card_le_card_erase (a := a) (s := B \ H)
  exact c.five_ten_no_two_retained_lows hSpokes hI hI10 hu (by omega)

open Classical in
theorem Context.five_private_swaps_only_high (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a x y : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5)
    (hGradeEight : (((bareRow G u) ∩ H).filter fun v => bareDegree G v = 8).card ≤ 1)
    (ha : a ∈ bareRow G u) (hx : OrdinaryPrivateAt G (bareRow G u) a x)
    (hy : OrdinaryPrivateAt G (bareRow G u) a y) (hne : x ≠ y) (hMiss : ¬ G.Adj x y) :
    a ∉ H ∧ x ∈ H ∧ y ∈ H := by
  let B := bareRow G u
  let S := B ∩ H
  let I := insert x (insert y (B.erase a))
  let T := S.erase a
  have hBHigh : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hS3 : S.card = 3 := by omega
  have hTlo : 2 ≤ T.card := by
    have h := pred_card_le_card_erase (s := S) (a := a)
    change S.card - 1 ≤ T.card at h
    omega
  have hThi : T.card ≤ 3 := (card_le_card (erase_subset a S)).trans_eq hS3
  have hTSub : T ⊆ I ∩ H := by
    intro v hv
    obtain ⟨hne, hvS⟩ := mem_erase.mp hv
    obtain ⟨hvB, hvH⟩ := mem_inter.mp hvS
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hvB⟩)), hvH⟩
  obtain ⟨hIlo, _, hGrades⟩ := c.five_private_swap_profile hSpokes hu hb hs ha hx hy hne hMiss
  change 4 ≤ (I ∩ H).card at hIlo
  have hGT4 : ¬ (I ∩ H).card ≤ 4 := by
    intro hUp
    have hI4 : (I ∩ H).card = 4 := by omega
    have hTooMany : T ⊆ S.filter (fun v => bareDegree G v = 8) := fun v hv =>
      mem_filter.mpr ⟨mem_of_mem_erase hv, hGrades hI4 v (hTSub hv)⟩
    change (S.filter (fun v => bareDegree G v = 8)).card ≤ 1 at hGradeEight
    have := card_le_card hTooMany
    omega
  have hIShape : I ∩ H ⊆ insert x (insert y T) := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvI
    · exact mem_insert_self _ _
    rcases mem_insert.mp hvI with rfl | hvI
    · exact mem_insert_of_mem (mem_insert_self _ _)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨ne_of_mem_erase hvI, mem_inter.mpr ⟨mem_of_mem_erase hvI, hvH⟩⟩))
  refine ⟨?_, ?_, ?_⟩
  · intro haH
    have hSize : T.card = 2 := by
      change (S.erase a).card = 2
      rw [card_erase_of_mem (mem_inter.mpr ⟨ha, haH⟩ : a ∈ S), hS3]
    have hi := (card_le_card hIShape).trans (card_insert_le _ _)
    have hj := card_insert_le y T
    exact hGT4 (by omega)
  · by_contra hxH
    have hISub : I ∩ H ⊆ insert y T := by
      intro v hv
      exact (mem_insert.mp (hIShape hv)).resolve_left (fun h => hxH (h ▸ (mem_inter.mp hv).2))
    have hi := (card_le_card hISub).trans (card_insert_le y T)
    exact hGT4 (by omega)
  · by_contra hyH
    have hISub : I ∩ H ⊆ insert x T := by
      intro v hv
      rcases mem_insert.mp (hIShape hv) with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun heq => hyH (heq ▸ (mem_inter.mp hv).2)))
    have hi := (card_le_card hISub).trans (card_insert_le x T)
    exact hGT4 (by omega)

#print axioms Context.five_private_swap_profile
#print axioms Context.five_no_private_triple
#print axioms Context.five_private_swaps_only_high

end Erdos151.Order67.TwelveHighTen

/- The ordinary private count of a bare eight-neighborhood. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two sum_fiber_sizes oneContact ordinaryContacts)
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.five_low_private_fibers_clique (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) (ha : a ∈ bareRow G u) :
    G.IsClique (fiber G (bareRow G u) (lows H \ bareRow G u) a : Set (Fin 67)) := by
  let B := bareRow G u
  intro x hx y hy hne
  by_contra hMiss
  have hxL := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hyL := (mem_sdiff.mp (mem_filter.mp hy).1).1
  have hxP := fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hyP := fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2
  obtain ⟨hWidth, _, _⟩ := c.five_private_swap_profile hSpokes hu hb hs ha hxP hyP hne hMiss
  let I := insert x (insert y (B.erase a))
  change 4 ≤ (I ∩ H).card at hWidth
  have hSub : I ∩ H ⊆ B ∩ H := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvI
    · exact ((mem_sdiff.mp hxL).2 hvH).elim
    rcases mem_insert.mp hvI with rfl | hvI
    · exact ((mem_sdiff.mp hyL).2 hvH).elim
    exact mem_inter.mpr ⟨mem_of_mem_erase hvI, hvH⟩
  have hCount := card_le_card hSub
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u :=
    (bare_row_cut (G := G) (H := H) u).1
  omega

open Classical in
theorem Context.five_grade_eight_old_spokes_at_most_one (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) :
    (((bareRow G u) ∩ H).filter fun v => bareDegree G v = 8).card ≤ 1 := by
  let B := bareRow G u
  let O := univ \ B
  let L := lows H \ B
  let W := (H \ B).erase u
  let P := (B ∩ H).filter fun v => bareDegree G v = 8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB8 : B.card = 8 := hb
  have hDom := (c.five_grade_eight_five_spoke_dominates hSpokes hu hb hs).1
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (hOld u h).1
  have hU : ordinaryContacts G B u = 8 := by
    change (B.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hB8]
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u :=
    (bare_row_cut (G := G) (H := H) u).1
  have hHPart := card_sdiff_add_card_inter H B
  rw [inter_comm H B, c.twelve] at hHPart
  have hW8 : W.card = 8 := by
    have hErase : W.card = (H \ B).card - 1 := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huB⟩)
    omega
  have hLBound := sum_le_sum (s := B) (fun a ha =>
    fiber_card_le_two c.many.fourFree (c.five_low_private_fibers_clique hSpokes hu hb hs ha))
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hB8] at hLBound
  have hPartition : (oneContact G B O).card ≤ (oneContact G B L).card + W.card := by
    have hSub : oneContact G B O ⊆ oneContact G B L ∪ W := by
      intro x hx
      obtain ⟨hxO, hx1⟩ := mem_filter.mp hx
      have hxB := (mem_sdiff.mp hxO).2
      by_cases hxH : x ∈ H
      · have hne : x ≠ u := fun h => by
          subst x
          change ordinaryContacts G B u = 1 at hx1
          omega
        exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hxH, hxB⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxH⟩, hxB⟩, hx1⟩)
    exact (card_le_card hSub).trans (card_union_le _ _)
  have hLedger := ordinary_private_card_add_degree_sum hB hDom
  change (∑ v ∈ B, G.degree v) + (oneContact G B O).card = _ at hLedger
  have hCharge := single_le_sum (s := O) (f := fun v => (B.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  change ordinaryContacts G B u - 2 ≤ _ at hCharge
  have hEach (v : Fin 67) (hv : v ∈ B) : G.degree v + (if v ∈ P then 3 else 0) ≤ 13 := by
    by_cases hp : v ∈ P
    · have h8 := (mem_filter.mp hp).2
      have hvH := (mem_inter.mp (mem_filter.mp hp).1).2
      have := c.five_grade_eight_degree_le_ten hSpokes hvH h8
      rw [if_pos hp]
      omega
    · simpa [hp] using c.degree_le_thirteen v
  have hFiltered : B.filter (· ∈ P) = P := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_inter.mp (mem_filter.mp h).1).1))
  have hDegrees := sum_le_sum hEach
  rw [sum_add_distrib, ← sum_filter, hFiltered, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, hB8] at hDegrees
  have hLedger' : (∑ v ∈ B, G.degree v) + (oneContact G B O).card =
      118 + ∑ x ∈ univ \ B, ((B.filter (G.Adj x)).card - 2) := by
    rw [hB8] at hLedger
    simpa using hLedger
  have hfO : (∑ x ∈ O, ((B.filter (G.Adj x)).card - 2)) =
      ∑ x ∈ univ \ B, ((B.filter (G.Adj x)).card - 2) := rfl
  have hf : 6 ≤ ∑ x ∈ univ \ B, ((B.filter (G.Adj x)).card - 2) := by
    simpa [O, hU] using hCharge
  have haL : (oneContact G B (lows H \ bareRow G u)).card = (oneContact G B L).card := rfl
  change P.card ≤ 1
  omega

#print axioms Context.five_grade_eight_old_spokes_at_most_one

end Erdos151.Order67.TwelveHighTen

/- A low or high holder uses a position in an ordinary private fiber. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two four_clique_absurd oneContact sum_fiber_sizes)
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.five_high_private_fiber_indep_le_two (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) (ha : a ∈ bareRow G u)
    {T : Finset (Fin 67)} (hT : T ⊆ fiber G (bareRow G u) (H \ bareRow G u) a)
    (hInd : G.IsIndepSet T) : T.card ≤ 2 := by
  by_contra! hLarge
  obtain ⟨X, hXT, hX3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  exact c.five_no_private_triple hSpokes hu hb hs ha hX3
    (fun v hv => fiber_private (hT (hXT hv)) (mem_sdiff.mp (mem_filter.mp (hT (hXT hv))).1).2)
    (hInd.mono (coe_subset.mpr hXT))

open Classical in
theorem Context.five_private_slot_types (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) (ha : a ∈ bareRow G u) :
    let B := bareRow G u
    let L := fiber G B (lows H \ B) a
    let U := fiber G B (H \ B) a
    (L.card ≤ 2) ∧ (L.card = 2 → U.card = 0) ∧ (L.card = 1 → U.card ≤ 2) ∧ U.card ≤ 5 := by
  let B := bareRow G u
  let L := fiber G B (lows H \ B) a
  let U := fiber G B (H \ B) a
  have hLow := c.five_low_private_fibers_clique hSpokes hu hb hs ha
  have hLow2 : L.card ≤ 2 := fiber_card_le_two c.many.fourFree hLow
  have hOld8 := c.five_grade_eight_old_spokes_at_most_one hSpokes hu hb hs
  have hUP {w : Fin 67} (hw : w ∈ U) : OrdinaryPrivateAt G B a w :=
    fiber_private hw (mem_sdiff.mp (mem_filter.mp hw).1).2
  have hLP {z : Fin 67} (hz : z ∈ L) : OrdinaryPrivateAt G B a z :=
    fiber_private hz (mem_sdiff.mp (mem_filter.mp hz).1).2
  have hSeen {w z : Fin 67} (hw : w ∈ U) (hz : z ∈ L) : G.Adj w z := by
    have hwH := (mem_sdiff.mp (mem_filter.mp hw).1).1
    have hzH := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).2
    by_contra hMiss
    exact hzH (c.five_private_swaps_only_high hSpokes hu hb hs hOld8 ha (hUP hw) (hLP hz)
      (fun h => hzH (h ▸ hwH)) hMiss).2.2
  have hBigL (hL : L.card = 2) : U.card = 0 := by
    by_contra hPos
    obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < L.card by omega)
    exact four_clique_absurd c.many.fourFree (hLP hx).2.1.symm (hLP hy).2.1.symm
      (hLow hx hy hne) (hUP hw).2.1 (hSeen hw hx) (hSeen hw hy)
  have hMixed (hL : L.card = 1) : U.card ≤ 2 := by
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < L.card by omega)
    have hIndep : G.IsIndepSet U := by
      intro x hx y hy _ hEdge
      exact four_clique_absurd c.many.fourFree (hUP hx).2.1.symm (hUP hy).2.1.symm
        hEdge (hLP hz).2.1 (hSeen hx hz).symm (hSeen hy hz).symm
    exact c.five_high_private_fiber_indep_le_two hSpokes hu hb hs ha Subset.rfl hIndep
  have hTriangle : G.CliqueFreeOn (U : Set (Fin 67)) 3 := by
    intro T hSub hT
    exact c.many.fourFree _ (hT.insert (a := a) fun v hv => (hUP (hSub hv)).2.1.symm)
  have hU5 := triangleFree_independentTwo_card_le_five hTriangle
    (fun T hT hIndep => c.five_high_private_fiber_indep_le_two hSpokes hu hb hs ha hT hIndep)
  exact ⟨hLow2, hBigL, hMixed, hU5⟩

open Classical in
theorem Context.five_fiber_high_low_partition (c : Context G H) (B : Finset (Fin 67)) (a : Fin 67) :
    (fiber G B (lows H \ B) a).card + (fiber G B (H \ B) a).card =
      (fiber G B (univ \ B) a).card := by
  let F := fiber G B (univ \ B) a
  have hLEq : fiber G B (lows H \ B) a = F.filter (· ∉ H) := by
    ext x
    simp only [F, lows, fiber, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hUEq : fiber G B (H \ B) a = F.filter (· ∈ H) := by
    ext x
    simp only [F, fiber, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [hLEq, hUEq, add_comm, card_filter_add_card_filter_not]

open Classical in
theorem Context.five_high_private_count_le_eight (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) (hs : spokes G H u = 5) :
    let B := bareRow G u
    (oneContact G B (H \ B)).card ≤ 8 := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have hB8 : B.card = 8 := hb
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have huB : u ∉ B := fun h => G.irrefl (hOld u h).1
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hHPart := card_sdiff_add_card_inter H B
  rw [inter_comm H B, c.twelve] at hHPart
  have hW8 : W.card = 8 := by
    have hErase : W.card = (H \ B).card - 1 := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huB⟩)
    omega
  have hSub : oneContact G B (H \ B) ⊆ W := by
    intro x hx
    obtain ⟨hxH, hx1⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_, hxH⟩
    intro h
    subst x
    have hAll (v : Fin 67) (hv : v ∈ B) : G.Adj u v := (hOld v hv).1
    change (B.filter (G.Adj u)).card = 1 at hx1
    rw [filter_eq_self.mpr hAll, hB8] at hx1
    omega
  exact (card_le_card hSub).trans_eq hW8

open Classical in
theorem Context.five_all_bare_eight_spoke_degrees_thirteen (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) :
    ∀ v ∈ bareRow G u, G.degree v = 13 := by
  let B := bareRow G u
  let O := univ \ B
  let F (a : Fin 67) := fiber G B O a
  let L (a : Fin 67) := fiber G B (lows H \ B) a
  let U (a : Fin 67) := fiber G B (H \ B) a
  have hB8 : B.card = 8 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hDom := (c.five_grade_eight_five_spoke_dominates hSpokes hu hb hs).1
  have hWeight (a : Fin 67) (ha : a ∈ B) : 5 * (F a).card ≤ 10 + 3 * (U a).card := by
    obtain ⟨hL, hTwo, hOne, hU⟩ := c.five_private_slot_types hSpokes hu hb hs ha
    change (L a).card ≤ 2 at hL
    have hPart : (L a).card + (U a).card = (F a).card := c.five_fiber_high_low_partition B a
    have hCases : (L a).card = 0 ∨ (L a).card = 1 ∨ (L a).card = 2 := by omega
    rcases hCases with h | h | h
    · change (U a).card ≤ 5 at hU
      omega
    · have hUCap : (U a).card ≤ 2 := hOne h
      omega
    · have hUZero : (U a).card = 0 := hTwo h
      omega
  have hTotal := sum_le_sum hWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hB8] at hTotal
  have hUSum : (∑ a ∈ B, (U a).card) = (oneContact G B (H \ B)).card :=
    sum_fiber_sizes G B (H \ B)
  have hFSum : (∑ a ∈ B, (F a).card) = (oneContact G B O).card := sum_fiber_sizes G B O
  have hHolders : (oneContact G B (H \ B)).card ≤ 8 :=
    c.five_high_private_count_le_eight hu hb hs
  have hUpper : (oneContact G B O).card ≤ 20 := by omega
  have hLedger := ordinary_private_card_add_degree_sum hB hDom
  change (∑ v ∈ B, G.degree v) + (oneContact G B O).card =
    2 * (67 - B.card) + ∑ v ∈ O, ((B.filter (G.Adj v)).card - 2) at hLedger
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCharge := single_le_sum (s := O) (f := fun v => (B.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2.1), hB8] at hCharge
  have hBound (v : Fin 67) (_ : v ∈ B) : G.degree v ≤ 13 := c.degree_le_thirteen v
  have hExact : (∑ v ∈ B, G.degree v) = ∑ _v ∈ B, (13 : Nat) := by
    have hDegrees := sum_le_sum hBound
    rw [sum_const, smul_eq_mul, hB8] at hDegrees ⊢
    omega
  exact (sum_eq_sum_iff_of_le hBound).mp hExact

#print axioms Context.five_all_bare_eight_spoke_degrees_thirteen

end Erdos151.Order67.TwelveHighTen

/- An all-high private fiber cannot contain four vertices. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private four_clique_absurd swap_two)
open ElevenHighThirteen (lows spokes bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.five_high_private_fiber_le_three (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u a : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5) (ha : a ∈ bareRow G u) :
    (fiber G (bareRow G u) (H \ bareRow G u) a).card ≤ 3 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let U := fiber G B (H \ B) a
  change U.card ≤ 3
  by_contra! hLarge
  have hB8 : B.card = 8 := hb
  have hBHigh : S.card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
  have hS3 : S.card = 3 := by omega
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hHPart := card_sdiff_add_card_inter H B
  rw [inter_comm H B, c.twelve] at hHPart
  change (H \ B).card + S.card = 12 at hHPart
  have hW8 : W.card = 8 := by
    have hErase : W.card = (H \ B).card - 1 := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huB⟩)
    omega
  have hOld8 := c.five_grade_eight_old_spokes_at_most_one hSpokes hu hb hs
  have hDeg13 := c.five_all_bare_eight_spoke_degrees_thirteen hSpokes hu hb hs
  have hGradeOld (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 7 := by
    have hBMax := c.five_grade_le_eight hSpokes v
    have hd := hDeg13 v (mem_inter.mp hv).1
    by_contra! hLarge
    have hEight := c.five_grade_eight_degree_le_ten hSpokes (mem_inter.mp hv).2 (by omega)
    omega
  have hUP {v : Fin 67} (hv : v ∈ U) : OrdinaryPrivateAt G B a v :=
    fiber_private hv (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hUH {v : Fin 67} (hv : v ∈ U) : v ∈ H := (mem_sdiff.mp (mem_filter.mp hv).1).1
  have hNoU : u ∉ U := by
    intro h
    have hOne : (B.filter (G.Adj u)).card = 1 := by
      rw [(mem_filter.mp h).2, card_singleton]
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2.1), hB8] at hOne
    omega
  have hUSub : U ⊆ W := fun v hv => mem_erase.mpr ⟨fun h => hNoU (h ▸ hv), (mem_filter.mp hv).1⟩
  have hPair (v : Fin 67) (hv : v ∈ U) : ∃ w ∈ U, v ≠ w ∧ ¬G.Adj v w := by
    by_contra! hComplete
    have hRem := card_erase_of_mem hv
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (U.erase v).card by omega)
    have hInd : G.IsIndepSet T := by
      intro x hx y hy _ hEdge
      have hxU := mem_of_mem_erase (hT hx)
      have hyU := mem_of_mem_erase (hT hy)
      have hvx := hComplete x hxU (ne_of_mem_erase (hT hx)).symm
      have hvy := hComplete y hyU (ne_of_mem_erase (hT hy)).symm
      exact four_clique_absurd c.many.fourFree (hUP hxU).2.1.symm (hUP hyU).2.1.symm hEdge
        (hUP hv).2.1 hvx hvy
    exact c.five_no_private_triple hSpokes hu hb hs ha hT3
      (fun w hw => hUP (mem_of_mem_erase (hT hw))) hInd
  have hGradePair {v w : Fin 67} (hv : v ∈ U) (hw : w ∈ U) (hne : v ≠ w)
      (hMiss : ¬ G.Adj v w) : bareDegree G v = 8 ∧ a ∉ H := by
    have haL := (c.five_private_swaps_only_high hSpokes hu hb hs hOld8 ha (hUP hv) (hUP hw) hne hMiss).1
    obtain ⟨_, hRaw, _⟩ := c.five_private_swap_profile hSpokes hu hb hs ha (hUP hv) (hUP hw) hne hMiss
    let J := insert v (insert w (B.erase a))
    have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
    obtain ⟨_, hSize⟩ := swap_two hB ha (hUP hv) (hUP hw) hne hMiss
    change J.card = B.card + 1 at hSize
    change 57 ≤ ∑ x ∈ J, bareDegree G x at hRaw
    have hFilter : J ∩ H = insert v (insert w S) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
        rcases mem_insert.mp hxJ with rfl | hxJ
        · exact mem_insert_self _ _
        rcases mem_insert.mp hxJ with rfl | hxJ
        · exact mem_insert_of_mem (mem_insert_self _ _)
        exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hxJ, hxH⟩))
      · intro hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨mem_insert_self _ _, hUH hv⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hUH hw⟩
        obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
        have hneA : x ≠ a := fun h => haL (h ▸ hxH)
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hneA, hxB⟩)), hxH⟩
    have hvOut : v ∉ insert w S := fun h => (mem_insert.mp h).elim hne
      (fun h => (hUP hv).1 (mem_inter.mp h).1)
    have hwOut : w ∉ S := fun h => (hUP hw).1 (mem_inter.mp h).1
    have hWidth : (J ∩ H).card = 5 := by
      rw [hFilter, card_insert_of_notMem hvOut, card_insert_of_notMem hwOut, hS3]
    have hCount := card_sdiff_add_card_inter J H
    have hSum := c.many.raw_partition_bound J
    rw [hFilter, sum_insert hvOut, sum_insert hwOut] at hSum
    have hUpper := sum_le_sum hGradeOld
    rw [sum_const, smul_eq_mul, hS3] at hUpper
    have hVTop := c.five_grade_le_eight hSpokes v
    have hWTop := c.five_grade_le_eight hSpokes w
    exact ⟨by omega, haL⟩
  have hU8 (v : Fin 67) (hv : v ∈ U) : bareDegree G v = 8 := by
    obtain ⟨w, hw, hne, hMiss⟩ := hPair v hv
    exact (hGradePair hv hw hne hMiss).1
  have haL : a ∉ H := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨w, hw, hne, hMiss⟩ := hPair v hv
    exact (hGradePair hv hw hne hMiss).2
  have hPure := (c.five_grade_eight_five_spoke_dominates hSpokes hu hb hs).2
  have hAt (v : Fin 67) (hv : v ∈ U) : 3 ≤ bareContacts G (W \ U) v := by
    have hSupport : H.filter (Bare G v) ⊆ (W \ U).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxH, hvx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := by
        intro hxB
        exact (hUP hv).2.2 x hxB (fun h => haL (h ▸ hxH)) hvx.1
      have hxU : x ∉ U := fun hx => hvx.2 ⟨a, (hUP hv).2.1.symm, (hUP hx).2.1.symm⟩
      have hxNe : x ≠ u := by
        intro h
        subst x
        exact (hUP hv).1 (mem_filter.mpr ⟨mem_univ v, hPure v hvx.1.symm⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxNe, mem_sdiff.mpr ⟨hxH, hxB⟩⟩, hxU⟩, hvx⟩
    have hCard : bareContacts G H v ≤ bareContacts G (W \ U) v := card_le_card hSupport
    have hV := hU8 v hv
    have hS := hSpokes v (hUH hv)
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hLower := sum_le_sum hAt
  rw [sum_const, smul_eq_mul, sum_bareContacts_comm] at hLower
  have hOther (w : Fin 67) (_ : w ∈ W \ U) : bareContacts G U w ≤ 2 :=
    c.five_high_private_fiber_indep_le_two hSpokes hu hb hs ha (filter_subset _ _)
      (bareNeighbors_independent G U w)
  have hUpper := sum_le_sum hOther
  rw [sum_const, smul_eq_mul] at hUpper
  have hRest : (W \ U).card = W.card - U.card := card_sdiff_of_subset hUSub
  omega

#print axioms Context.five_high_private_fiber_le_three

end Erdos151.Order67.TwelveHighTen

/- The five-spoke branch at independence ten with twelve highs. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes)
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.five_grade_eight_five_spoke_unique (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H)
    (hb : bareDegree G u = 8) (hs : spokes G H u = 5)
    (hwb : bareDegree G w = 8) (hws : spokes G H w = 5) : u = w := by
  let B := bareRow G u
  let O := univ \ B
  let W := (H \ B).erase u
  let F (a : Fin 67) := fiber G B O a
  let L (a : Fin 67) := fiber G B (lows H \ B) a
  let U (a : Fin 67) := fiber G B (H \ B) a
  have hB8 : B.card = 8 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hDom := (c.five_grade_eight_five_spoke_dominates hSpokes hu hb hs).1
  have hAll13 := c.five_all_bare_eight_spoke_degrees_thirteen hSpokes hu hb hs
  have hLower : 20 ≤ (oneContact G B O).card := by
    have hLedger := ordinary_private_card_add_degree_sum hB hDom
    change (∑ v ∈ B, G.degree v) + (oneContact G B O).card =
      2 * (67 - B.card) + ∑ v ∈ O, ((B.filter (G.Adj v)).card - 2) at hLedger
    rw [sum_congr rfl hAll13, sum_const, smul_eq_mul, hB8] at hLedger
    have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
    have hCharge := single_le_sum (s := O) (f := fun v => (B.filter (G.Adj v)).card - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2.1), hB8] at hCharge
    omega
  have hWeight (a : Fin 67) (ha : a ∈ B) : 2 * (F a).card ≤ 4 + (U a).card := by
    obtain ⟨hL, hTwo, hOne, _⟩ := c.five_private_slot_types hSpokes hu hb hs ha
    change (L a).card ≤ 2 at hL
    have hU : (U a).card ≤ 3 := c.five_high_private_fiber_le_three hSpokes hu hb hs ha
    have hCut : (L a).card + (U a).card = (F a).card := c.five_fiber_high_low_partition B a
    have hCases : (L a).card = 0 ∨ (L a).card = 1 ∨ (L a).card = 2 := by omega
    rcases hCases with h | h | h
    · omega
    · have hU2 : (U a).card ≤ 2 := hOne h
      omega
    · have hU0 : (U a).card = 0 := hTwo h
      omega
  have hUSum : (∑ a ∈ B, (U a).card) = (oneContact G B (H \ B)).card :=
    sum_fiber_sizes G B (H \ B)
  have hFSum : (∑ a ∈ B, (F a).card) = (oneContact G B O).card := sum_fiber_sizes G B O
  have hHolders : (oneContact G B (H \ B)).card ≤ 8 := c.five_high_private_count_le_eight hu hb hs
  have hExact : (∑ a ∈ B, 2 * (F a).card) = ∑ a ∈ B, (4 + (U a).card) := by
    have hTotal := sum_le_sum hWeight
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hB8, hUSum, hFSum] at hTotal ⊢
    omega
  have hHighCount : (oneContact G B (H \ B)).card = 8 := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hB8, hUSum, hFSum] at hExact
    omega
  have hSlotEq (a : Fin 67) (ha : a ∈ B) : 2 * (F a).card = 4 + (U a).card :=
    (sum_eq_sum_iff_of_le hWeight).mp hExact a ha
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hW8 : W.card = 8 := by
    have hCut : (B ∩ H).card + spokes G H u = bareDegree G u := (bare_row_cut (G := G) (H := H) u).1
    have hHPart := card_sdiff_add_card_inter H B
    rw [inter_comm H B, c.twelve] at hHPart
    have hErase : W.card = (H \ B).card - 1 := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huB⟩)
    omega
  have hAll : oneContact G B (H \ B) = W := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    obtain ⟨hxH, hx1⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_, hxH⟩
    intro heq
    subst x
    have hAll (v : Fin 67) (hv : v ∈ B) : G.Adj u v := (mem_filter.mp hv).2.1
    change (B.filter (G.Adj u)).card = 1 at hx1
    rw [filter_eq_self.mpr hAll, hB8] at hx1
    omega
  by_contra hne
  have hwB : w ∉ B := fun h => by
    have h13 := hAll13 w h
    have h10 := c.five_grade_eight_degree_le_ten hSpokes hw hwb
    omega
  have hwW : w ∈ W := mem_erase.mpr ⟨fun h => hne h.symm, mem_sdiff.mpr ⟨hw, hwB⟩⟩
  rw [← hAll] at hwW
  have hOne : (B.filter (G.Adj w)).card = 1 := (mem_filter.mp hwW).2
  obtain ⟨a, ha⟩ := card_eq_one.mp hOne
  have haB : a ∈ B := (mem_filter.mp (show a ∈ B.filter (G.Adj w) by rw [ha]; simp)).1
  have hwU : w ∈ U a := mem_filter.mpr ⟨(mem_filter.mp hwW).1, ha⟩
  have hUPos : 0 < (U a).card := card_pos.mpr ⟨w, hwU⟩
  have hL1 : (L a).card = 1 := by
    have hEq := hSlotEq a haB
    have hPart : (L a).card + (U a).card = (F a).card := c.five_fiber_high_low_partition B a
    have hU3 : (U a).card ≤ 3 := c.five_high_private_fiber_le_three hSpokes hu hb hs haB
    obtain ⟨hL, hTwo, _, _⟩ := c.five_private_slot_types hSpokes hu hb hs haB
    change (L a).card ≤ 2 at hL
    by_cases hL2 : (L a).card = 2
    · have hU0 : (U a).card = 0 := hTwo hL2
      omega
    · omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (L a).card by omega)
  have hzH : z ∉ H := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).2
  have hwP := fiber_private hwU hwB
  have hzP := fiber_private hz (mem_sdiff.mp (mem_filter.mp hz).1).2
  have hwPure := (c.five_grade_eight_five_spoke_dominates hSpokes hw hwb hws).2
  have hMiss : ¬G.Adj w z := fun h => (hwPure a hwP.2.1).2 ⟨z, h.symm, hzP.2.1⟩
  have hOld8 := c.five_grade_eight_old_spokes_at_most_one hSpokes hu hb hs
  exact hzH (c.five_private_swaps_only_high hSpokes hu hb hs hOld8 haB hwP hzP
    (fun h => hzH (h ▸ hw)) hMiss).2.2

open Classical in
theorem Context.five_spokes_impossible (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI10 := hMax.card_eq.trans c.ten
  have hTwo := c.five_maximum_has_two_eight_fives hSpokes hMax.isIndepSet hI10
  obtain ⟨u, hu, w, hw, hne⟩ := one_lt_card.mp (by omega :
    1 < ((I ∩ H).filter fun v => bareDegree G v = 8 ∧ spokes G H v = 5).card)
  obtain ⟨huH, hu8, hu5⟩ := mem_filter.mp hu
  obtain ⟨hwH, hw8, hw5⟩ := mem_filter.mp hw
  exact hne (c.five_grade_eight_five_spoke_unique hSpokes (mem_inter.mp huH).2
    (mem_inter.mp hwH).2 hu8 hu5 hw8 hw5)

#print axioms Context.five_spokes_impossible

end Erdos151.Order67.TwelveHighTen
