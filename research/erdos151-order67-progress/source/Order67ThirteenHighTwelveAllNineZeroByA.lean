import Order67ThirteenHighTwelveAllNineIncidenceProbes

/-!
Adapted from Drefetr/open-math-agents at a9c272ea1a9710962cdb1b78c3a56d54e7a071a6,
Order67ThirteenHighTwelveAllNineZeroLows.lean, theorem rank_twelve_all_nine_zero_lows.
Every selected high outside A uses one of the two low-incidence units.
-/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)

open Classical in
theorem rank_twelve_all_nine_zero_by_A
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x = 9) :
    let A := H.filter (fun v => spokes G H v = 7)
    ∃ X ⊆ A, G.IsIndepSet X ∧ ∃ Z ⊆ lows H, 10 ≤ Z.card + X.card ∧
      ∀ l ∈ Z, bareContacts G H l = 0 := by
  intro A
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI12 := hMax.card_eq.trans hAlpha
  let S := I ∩ H
  let L := I \ H
  let O := H \ S
  have hSH : S ⊆ H := inter_subset_right
  have hSI := hI.mono (coe_subset.mpr (show S ⊆ I from inter_subset_left))
  have hCard : L.card + S.card = 12 := (card_sdiff_add_card_inter I H).trans hI12
  have hO : O.card = 13 - S.card := card_sdiff_of_subset hSH |>.trans (congrArg (fun n => n - S.card) hH)
  let X := S ∩ A
  have hXS : X ⊆ S := inter_subset_left
  have hXA : X ⊆ A := inter_subset_right
  have hXI : G.IsIndepSet X := hSI.mono (coe_subset.mpr hXS)
  have hXAcard : (S \ A).card + X.card = S.card := card_sdiff_add_card_inter S A
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hBudget := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9)
    (fun x hx => (hB x (mem_inter.mp hx).2).le)
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * L.card + 9 * S.card at hBudget
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hHigh (x : Fin 67) (hx : x ∈ S) :
      2 + (if x ∈ S \ A then 1 else 0) ≤ bareContacts G H x := by
    have h := all_nine_bare_degree_cut hB (hSH hx)
    have hs := hSp x (hSH hx)
    by_cases he : x ∈ S \ A
    · have hn : spokes G H x ≠ 7 :=
        fun hx7 => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨hSH hx, hx7⟩)
      rw [if_pos he]
      omega
    · rw [if_neg he]
      omega
  have hCross : 2 * S.card + (S \ A).card ≤ ∑ x ∈ O, bareContacts G S x := by
    rw [sum_outside_contacts (H := H) hSI]
    have hf : S.filter (fun x => x ∈ S \ A) = S \ A := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,
        fun hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hx⟩⟩
    have hl := sum_le_sum hHigh
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, hf,
      sum_const, smul_eq_mul, mul_one] at hl
    simpa [Nat.mul_comm] using hl
  have hOut : O ⊆ univ \ I := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hin =>
    (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hin, (mem_sdiff.mp hx).1⟩)⟩
  have hCap := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G I x - 2)
    hOut (fun _ _ _ => Nat.zero_le _)
  have hPartition (x : Fin 67) : bareContacts G I x = bareContacts G S x + bareContacts G L x := by
    simpa only [Nat.add_comm] using (bareContacts_partition (G := G) (I := I) (H := H) x).symm
  have hBal := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) I O
  have hSum : (∑ x ∈ O, bareContacts G I x) =
      (∑ x ∈ O, bareContacts G S x) + (∑ x ∈ O, bareContacts G L x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => hPartition x)
  rw [hSum, hO] at hBal
  have hLowZero (x : Fin 67) (hx : x ∈ S) : bareContacts G L x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hlL, hxl⟩ := mem_filter.mp hl
    exact hI (mem_inter.mp hx).1 (mem_sdiff.mp hlL).1 hxl.1.ne hxl.1
  have hLAll : (∑ l ∈ L, bareContacts G H l) = ∑ x ∈ O, bareContacts G L x := by
    rw [sum_bareContacts_comm]
    have h := sum_sdiff (f := bareContacts G L) hSH
    rw [sum_eq_zero hLowZero, add_zero] at h
    exact h.symm
  have hAtMostTwo : (∑ l ∈ L, bareContacts G H l) + (S \ A).card ≤ 2 := by
    have hLe := card_le_card hSH
    omega
  let Z := L.filter (fun l => bareContacts G H l = 0)
  let C := L.filter (fun l => bareContacts G H l ≠ 0)
  have hC : C.card + (S \ A).card ≤ 2 := by
    have h := sum_le_sum (s := C) (f := fun _ => (1 : ℕ)) (g := bareContacts G H)
      (fun l hl => Nat.pos_of_ne_zero (mem_filter.mp hl).2)
    rw [sum_const, smul_eq_mul, mul_one] at h
    have hu := sum_le_sum_of_subset_of_nonneg (f := bareContacts G H)
      (show C ⊆ L from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hZ : Z.card + C.card = L.card := card_filter_add_card_filter_not (s := L) fun l => bareContacts G H l = 0
  refine ⟨X, hXA, hXI, Z, ?_, by omega, fun l hl => (mem_filter.mp hl).2⟩
  intro l hl
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hl).1).2⟩

#print axioms rank_twelve_all_nine_zero_by_A
end Erdos151.Order67.RankTwelveCrossing
