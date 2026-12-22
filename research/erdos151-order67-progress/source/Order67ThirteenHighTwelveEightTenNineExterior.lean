import Order67ThirteenHighTwelveEightTenNineLeafSupport

/-! The exterior neighbor of a leaf is the unique nonfamily high in its terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_nine_leaf_terminal
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {v m y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hF : 42 ≤ ((eightTenHighs G H).biUnion (TwelveHighUpper.exclusiveLows G H)).card)
    (hSP : S ⊆ eightTenHighs G H) (hS6 : S.card = 6)
    (hLeaf : ∀ x ∈ S, bareContacts G (eightTenHighs G H \ S) x = 1)
    (hMid : ∀ x ∈ eightTenHighs G H \ S, bareContacts G S x = 2)
    (hv : v ∈ S) (hm : m ∈ eightTenHighs G H \ S) (hvm : Bare G v m)
    (hy : y ∈ H \ eightTenHighs G H) (hvy : Bare G v y) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
      J ∩ eightTenHighs G H = insert m (S \ S.filter (Bare G m)) ∧
      J ∩ H = insert y (J ∩ eightTenHighs G H) ∧
      bareContacts G (J \ H) v = 6 ∧ 8 ≤ bareContacts G J v ∧
      10 ≤ bareDegree G y ∧ (spokes G H y = 6 ∨ (spokes G H y = 7 ∧ bareDegree G y = 10)) ∧
      4 + (8 - spokes G H y) ≤ (exclusiveLows G H v).card ∧
        ((eightTenHighs G H).biUnion (exclusiveLows G H)).card ≤ 43 ∧
      ((bareDegree G y = 10 → ∀ w ≠ v, bareContacts G J w ≤ 2) ∧
        ∀ U : Finset (Fin 67), v ∉ U → (∑ w ∈ U, (bareContacts G J w - 2)) ≤ bareDegree G y - 10) := by
  let P := eightTenHighs G H
  have hp := hSP hv
  obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hp
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,_⟩ :=
    rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  obtain ⟨_,hCount,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ hJ12 hJ6 hRet.ge hTot
  let F := P.biUnion (TwelveHighUpper.exclusiveLows G H)
  have hCap := rank_twelve_eight_ten_family_coverage ctx hJ hJ12 hJ6
  have hyH := (mem_sdiff.mp hy).1
  have hyP := (mem_sdiff.mp hy).2
  have hyJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvy⟩,hyH⟩)
  have hP5 : 5 ≤ (J ∩ P).card := by
    change 42 ≤ F.card at hF
    change F.card ≤ 33 + 2 * (J ∩ P).card at hCap
    omega
  have he := rank_twelve_eight_ten_nine_leaf_support hSP hS6 hLeaf hMid hv hm hvm hJ hKeep hP5
  have hs : insert y (J ∩ P) ⊆ J ∩ H := insert_subset (mem_inter.mpr ⟨hyJ,hyH⟩) (fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(filter_subset _ _) (mem_inter.mp hx).2⟩)
  have hyn : y ∉ J ∩ P := fun h => hyP (mem_inter.mp h).2
  have hRow : J ∩ H = insert y (J ∩ P) := by
    symm
    apply eq_of_subset_of_card_le hs
    rw [card_insert_of_notMem hyn,hJ6]
    omega
  have hEq : (J ∩ P).card = 5 := by
    have hc := congrArg card hRow
    rw [card_insert_of_notMem hyn,hJ6] at hc
    omega
  have hHighSum : (∑ x ∈ J ∩ H, bareDegree G x) = bareDegree G y + 50 := by
    rw [hRow,sum_insert hyn,
      show (∑ x ∈ J ∩ P, bareDegree G x) = ∑ _x ∈ J ∩ P, (10 : ℕ) from sum_congr rfl
        (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2.2),sum_const,smul_eq_mul,hEq]
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (lt_of_lt_of_le (by decide : 0 < 6) hRet.ge)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hLow := (card_sdiff_add_card_inter J H).trans hJ12
  have hBudget := ctx.raw_partition_bound J
  rw [hHighSum] at hBudget
  have hy10 : 10 ≤ bareDegree G y := by omega
  have hyCap := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hyH
  have hyDef := single_le_sum (s := J ∩ H) (f := fun x => 8 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hyJ,hyH⟩)
  change 8 - spokes G H y ≤ ManyHigh.spokeDeficit G H J at hyDef
  have h8 : spokes G H y ≠ 8 := fun hc => hyP (mem_filter.mpr ⟨hyH,hc,by omega⟩)
  have h11 : ¬ (bareDegree G y = 11 ∧ spokes G H y = 7) := fun ⟨hb,hc⟩ => hNoQ y hyH hb hc
  have h84 : F.card ≤ 43 := by
    change F.card ≤ 33 + 2 * (J ∩ P).card at hCap
    omega
  have hX := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hvH hJ hJ12 hJ6 hRet.ge
  refine ⟨J,hJ,hJ12,hJ6,he,hRow,hRet,hTot,hy10,by omega,(Nat.add_le_add_left hyDef 4).trans hX,by simpa using h84,?_⟩
  have hMass (U : Finset (Fin 67)) (hvU : v ∉ U) :
      (∑ w ∈ U, (bareContacts G J w - 2)) ≤ bareDegree G y - 10 := by
    let e (x : Fin 67) := bareContacts G J x - 2
    have hE (w : Fin 67) (hwJ : w ∈ J) : e w = 0 := by
      have hEmpty : J.filter (Bare G w) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz,hb⟩ := mem_filter.mp hz
        exact hJ hwJ hz hb.1.ne hb.1
      change (J.filter (Bare G w)).card - 2 = _
      simp [hEmpty]
    have hEq : (∑ w ∈ U \ J, e w) = ∑ w ∈ U, e w :=
      sum_subset sdiff_subset fun w hwU hw => hE w (by by_contra hn; exact hw (mem_sdiff.mpr ⟨hwU,hn⟩))
    have hSub : insert v (U \ J) ⊆ univ \ J := by
      apply insert_subset (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have hPair := sum_le_sum_of_subset_of_nonneg (f := e) hSub (by intros; omega)
    rw [sum_insert (fun h => hvU (mem_sdiff.mp h).1),hEq] at hPair
    change bareContacts G J v - 2 + (∑ w ∈ U, e w) ≤
      ∑ w ∈ univ \ J, (bareContacts G J w - 2) at hPair
    change (∑ w ∈ U, e w) ≤ _
    omega
  refine ⟨?_,hMass⟩
  intro hb w hwv
  have h := hMass {w} (by simpa using hwv.symm)
  rw [sum_singleton,hb] at h
  omega

#print axioms rank_twelve_eight_ten_nine_leaf_terminal
end Erdos151.Order67
