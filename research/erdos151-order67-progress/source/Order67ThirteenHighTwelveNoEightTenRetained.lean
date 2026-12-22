import Order67ThirteenHighTwelveNoEightTenLowIndependence

/-! With no eight-spoke tens, six retained low spokes already prevent a maximum twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_eight_ten_retained_spoke_local_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hSize : I.card = 10 ∧ 8 ≤ bareContacts G (I \ H) v ∨
      I.card = 11 ∧ 7 ≤ bareContacts G (I \ H) v ∨
      I.card = 12 ∧ 6 ≤ bareContacts G (I \ H) v) : False := by
  have hOld : 6 ≤ bareContacts G (I \ H) v := by rcases hSize with h | h | h <;> omega
  have hvI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hvH,hvI⟩)
  rw [hH] at hMark
  have hUpper := rank_twelve_no_eight_ten_raw_cap (I := I) ctx hH hAlpha hP
  have hPart := (card_sdiff_add_card_inter I H)
  have hLow : bareContacts G (I \ H) v ≤ (I \ H).card := card_le_card (filter_subset _ _)
  have hTot := bareContacts_partition (G := G) (I := I) (H := H) v
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvI⟩)
  rcases hSize with ⟨h10,h8⟩ | ⟨h11,h7⟩ | ⟨h12,h6⟩
  · have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal h10
    have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 12)
      (fun x _ => (bare_degree_le_independence_number G x).trans hAlpha.le)
    omega
  · have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hI hLocal h11
    omega
  · have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI hLocal h12
    omega

open Classical in
theorem rank_twelve_no_eight_ten_no_ten_retaining_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hRet : 8 ≤ bareContacts G (I \ H) v) : False := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hJSize := (enlargement_chain_bounds hChain).1
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let L := (I \ H).filter (Bare G v)
  have hsub : L ⊆ I := (filter_subset (Bare G v) (I \ H)).trans sdiff_subset
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset _) hsub
    (show Disjoint (∅ : Finset (Fin 67)) L by simp)
  simp at hKeep
  have hc := card_le_card (show L ∩ J ⊆ (J \ H).filter (Bare G v) from by
    intro x hx
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxI,hvx⟩ := mem_filter.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxI).2⟩,hvx⟩)
  change (L ∩ J).card ≤ bareContacts G (J \ H) v at hc
  change 8 ≤ L.card at hRet
  exact rank_twelve_no_eight_ten_retained_spoke_local_bound ctx hH hAlpha hP hvH hJ hLocal
    (by rcases (show J.card = 10 ∨ J.card = 11 ∨ J.card = 12 by omega) with h | h | h
        · exact Or.inl ⟨h,by omega⟩
        · exact Or.inr (Or.inl ⟨h,by omega⟩)
        · exact Or.inr (Or.inr ⟨h,by omega⟩))

#print axioms rank_twelve_no_eight_ten_no_ten_retaining_eight
end Erdos151.Order67
