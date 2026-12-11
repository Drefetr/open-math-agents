import Order67ThirteenHighTwelveNoEightNoTenOneLowerMaximum

/-! A regular high graph after deletion of a sufficiently deficient hub leaves five contact-free lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_regular_hub_five_zero_lows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hwH : w ∈ H) (hwDef : 2 ≤ 7 - spokes G H w)
    (hReg : ∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2) :
    ∃ L ⊆ lows H, 5 ≤ L.card ∧ ∀ l ∈ L, bareContacts G (H.erase w) l = 0 := by
  let P := H.erase w
  have hP12 : P.card = 12 := by simp [P, card_erase_of_mem hwH, hH]
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI12 := hMax.card_eq.trans hAlpha
  let L := I \ H
  let S := I ∩ H
  have hCard : L.card + S.card = 12 := (card_sdiff_add_card_inter I H).trans hI12
  have hLSub : L ⊆ lows H := fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hl).2⟩
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hUpper := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9)
    (fun v hv => hB v (mem_inter.mp hv).2)
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * L.card + 9 * S.card at hUpper
  have hEdge (l : Fin 67) (hl : l ∈ L) (v : Fin 67) (hlv : Bare G l v) : v ∉ I :=
    fun h => hI (mem_sdiff.mp hl).1 h hlv.1.ne hlv.1
  by_cases hwI : w ∈ I
  · have hwS : w ∈ S := mem_inter.mpr ⟨hwI, hwH⟩
    have hSub : S.erase w ⊆ P := fun x hx =>
      mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_of_mem_erase hx)).2⟩
    have hInd : G.IsIndepSet (S.erase w) := hI.mono (coe_subset.mpr ((erase_subset _ _).trans inter_subset_left))
    have hWidth := (rank_twelve_regular_high_support_cap hP12 hReg hSub hInd).1
    rw [card_erase_of_mem hwS] at hWidth
    have hBudget := rank_twelve_no_eight_maximum_low_contact_budget ctx hH hAlpha hSp hI hI12
    change (∑ v ∈ S, (7 - spokes G H v)) + ∑ v ∈ H \ I, bareContacts G L v ≤ 2 at hBudget
    have hwPart := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hwS
    have hZero : (∑ v ∈ H \ I, bareContacts G L v) = 0 := by omega
    refine ⟨L, hLSub, by omega, ?_⟩
    intro l hl
    by_contra! h
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (P.filter (Bare G l)).card from Nat.pos_of_ne_zero h)
    obtain ⟨hvP, hlv⟩ := mem_filter.mp hv
    have hPos : 0 < bareContacts G L v := card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, flipBare hlv⟩⟩
    have hc := single_le_sum (s := H \ I) (f := bareContacts G L) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_of_mem_erase hvP, hEdge l hl v hlv⟩)
    omega
  · have hSP : S ⊆ P := fun v hv =>
      mem_erase.mpr ⟨fun h => hwI (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
    have hSInd : G.IsIndepSet S := hI.mono (coe_subset.mpr inter_subset_left)
    obtain ⟨hWidth, hCols⟩ := rank_twelve_regular_high_support_cap hP12 hReg hSP hSInd
    have hS6 : S.card = 6 := by omega
    have hEx : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 0 := by omega
    refine ⟨L, hLSub, by omega, ?_⟩
    intro l hl
    by_contra! h
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (P.filter (Bare G l)).card from Nat.pos_of_ne_zero h)
    obtain ⟨hvP, hlv⟩ := mem_filter.mp hv
    have hvI := hEdge l hl v hlv
    have h2 := hCols hS6 v (mem_sdiff.mpr ⟨hvP, fun h => hvI (mem_inter.mp h).1⟩)
    have hc := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) v
    change bareContacts G L v + bareContacts G S v = _ at hPart
    have hPos : 0 < bareContacts G L v := card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, flipBare hlv⟩⟩
    omega

#print axioms rank_twelve_regular_hub_five_zero_lows
end Erdos151.Order67
