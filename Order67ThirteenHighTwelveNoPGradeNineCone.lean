import Order67ThirteenHighTwelveNoPMixedLeafSets
import Order67ThirteenHighTwelveNoPTenMixedNineSevenPureRound4

/-!
Independence twelve. No bound on the number of marked highs is used here.
A high missing all eight low spokes forces a 7+5 terminal under grade cap nine.
If the starting high is a bare neighbour, the terminal is saturated.
-/
namespace Erdos151.Order67.GradeNineCone
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {u v : Fin 67}

theorem missed_row_terminal
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu8 : spokes G H u = 8) (hvH : v ∈ H)
    (hMiss : ∀ l ∈ (lows H).filter (Bare G u), ¬ G.Adj v l) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧
      (J ∩ H).card = 7 ∧ v ∈ J ∧ bareContacts G (J \ H) u = 5 ∧
      87 ≤ ∑ x ∈ J, bareDegree G x := by
  let C := (lows H).filter (Bare G u)
  let I := insert v C
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hC8 : C.card = 8 := hu8
  have hLow (l : Fin 67) (hl : l ∈ C) : l ∉ H :=
    (mem_sdiff.mp (mem_filter.mp hl).1).2
  have hn : v ∉ C := fun h => hLow _ h hvH
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hI9 : I.card = 9 := by dsimp only [I]; rw [card_insert_of_notMem hn,hC8]
  have hIH : I ∩ H = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      exact mem_singleton.mpr ((mem_insert.mp hxI).resolve_right (fun h => hLow x h hxH))
    · intro hx
      rw [mem_singleton.mp hx]
      exact mem_inter.mpr ⟨mem_insert_self _ _,hvH⟩
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLoss,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hIH,card_singleton] at hWidth
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hm : m ≤ 3 := by omega
  have hDiff : (C \ J).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left J (show C ⊆ I from subset_insert _ _))).trans hLoss
  have hPartC := card_sdiff_add_card_inter C J
  have hRet : 8 ≤ bareContacts G (J \ H) u + m := by
    have hs : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro l hl
      obtain ⟨hc,hj⟩ := mem_inter.mp hl
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,hLow l hc⟩,(mem_filter.mp hc).2⟩
    have h := card_le_card hs
    change (C ∩ J).card ≤ bareContacts G (J \ H) u at h
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hCut := bareContacts_partition (G := G) (I := J) (H := H) u
  have hUp := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 9)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + 9 * (J ∩ H).card at hUp
  have hPart := card_sdiff_add_card_inter J H
  have h12 : J.card = 12 := by
    by_contra hn12
    rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 by omega) with h9|h10|h11
    · have hf : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLoc h9
      omega
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLoc h10
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLoc h11
      omega
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLoc h12
  have hs : (J ∩ H).card = 7 := by omega
  have hvJ : v ∈ J := by
    by_contra hv
    have h : 0 < (({v} : Finset (Fin 67)) \ J).card :=
      card_pos.mpr ⟨v,mem_sdiff.mpr ⟨mem_singleton_self _,hv⟩⟩
    omega
  have hl : bareContacts G (J \ H) u ≤ (J \ H).card := card_le_card (filter_subset _ _)
  exact ⟨J,hJ,hLoc,h12,hs,hvJ,by omega,by omega⟩

theorem saturated_other_columns
    (ctx : ManyHigh.Context G H) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (h12 : J.card = 12) (h7 : (J ∩ H).card = 7)
    (hu : u ∉ J) (h6 : 6 ≤ bareContacts G J u) :
    (∑ x ∈ J, bareDegree G x) = 88 ∧ (∀ x ∈ J ∩ H, bareDegree G x = 9) ∧
      ∀ y ∉ J, y ≠ u → bareContacts G J y ≤ 2 := by
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hEx := sum_erase_add (univ \ J) (fun x => bareContacts G J x - 2)
    (mem_sdiff.mpr ⟨mem_univ _,hu⟩)
  have hB := ctx.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hEach (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 9 :=
    hGrade x (mem_inter.mp hx).2
  have hs := sum_le_sum hEach
  have he : (∑ x ∈ J ∩ H, bareDegree G x) = ∑ _x ∈ J ∩ H, (9 : ℕ) := by
    rw [sum_const,smul_eq_mul] at hs ⊢
    omega
  rw [sum_const,smul_eq_mul] at hs
  refine ⟨by omega, (sum_eq_sum_iff_of_le hEach).mp he, ?_⟩
  intro y hy hne
  have hc := single_le_sum (s := (univ \ J).erase u) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩)
  omega

#print axioms missed_row_terminal
#print axioms saturated_other_columns
end Erdos151.Order67.GradeNineCone
