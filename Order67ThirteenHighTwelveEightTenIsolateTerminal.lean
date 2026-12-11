import Order67ThirteenHighTwelveEightTenAmbient

/-! An isolated family high's exact terminal keeps two exterior neighbors and four family hubs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eight_ten_isolate_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ eightTenHighs G H) (hIsol : bareContacts G (eightTenHighs G H) v = 0) :
    let P := eightTenHighs G H
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
      (J ∩ P).card = 4 ∧ (J ∩ H) \ P = (H \ P).filter (Bare G v) ∧
      bareContacts G (J \ H) v = 6 ∧ spokeDeficit G H J = 2 ∧
      (∑ x ∈ J ∩ H, bareDegree G x) = 60 ∧ (∑ x ∈ J ∩ H, spokes G H x) = 46 ∧
      6 ≤ (exclusiveLows G H v).card ∧ ∀ w ≠ v, bareContacts G J w ≤ 2 := by
  intro P
  change bareContacts G P v = 0 at hIsol
  have hP : P ⊆ H := filter_subset _ _
  obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
  let S := J ∩ H
  let E := S \ P
  let R := (H \ P).filter (Bare G v)
  have hR : R.card = 2 := by
    obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) v
    have hc := bareContacts_partition (G := G) (I := H) (H := P) v
    rw [inter_eq_right.mpr hP] at hc
    change bareContacts G (H \ P) v = 2
    omega
  have hRsub : R ⊆ E := by
    intro x hx
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    obtain ⟨hxH,hxP⟩ := mem_sdiff.mp hx
    have hxJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvx⟩,hxH⟩)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxP⟩
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  obtain ⟨h4,hCount,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ hJ12 hJ6 hRet.ge hTot
  change 4 ≤ (J ∩ P).card at h4
  change 6 ≤ (J ∩ P).card + spokeDeficit G H J at hCount
  have hSP : S ∩ P = J ∩ P := by rw [inter_assoc,inter_eq_right.mpr hP]
  have hE := card_le_card hRsub
  have hSC := card_sdiff_add_card_inter S P
  change E.card + (S ∩ P).card = S.card at hSC
  rw [hSP,show S.card = 6 from hJ6] at hSC
  have hEq4 : (J ∩ P).card = 4 := by omega
  have hD2 : spokeDeficit G H J = 2 := by omega
  have hE2 : E.card = 2 := by omega
  have hER : E = R := (eq_of_subset_of_card_le hRsub (by omega)).symm
  have hSpSum : (∑ x ∈ S, spokes G H x) + spokeDeficit G H J = S.card * 8 := by
    change (∑ x ∈ S, spokes G H x) + (∑ x ∈ S, (8 - spokes G H x)) = _
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (8 : ℕ) := sum_congr rfl (fun x hx => by
        have hc := ctx.spokesCap x (mem_inter.mp hx).2
        omega)
      _ = _ := by simp
  have hSp46 : (∑ x ∈ S, spokes G H x) = 46 := by
    rw [show S.card = 6 from hJ6,hD2] at hSpSum
    omega
  have hExclusive := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hvH hJ hJ12 hJ6 hRet.ge
  rw [hD2] at hExclusive
  have hCap (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + (8 - spokes G H x) + (if x ∈ P then 1 else 0) := by
    have hxH := (mem_inter.mp hx).2
    have h8 := ctx.spokesCap x hxH
    have h18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hxH
    have hb := (bare_degree_le_independence_number G x).trans hAlpha.le
    have hInd := single_le_sum (s := S) (f := fun q => 8 - spokes G H q) (fun _ _ => Nat.zero_le _) hx
    change 8 - spokes G H x ≤ spokeDeficit G H J at hInd
    by_cases hp : x ∈ P
    · have hh := (mem_filter.mp hp).2.2
      simp [hp,hh]
    · have hNo10 : ¬ (spokes G H x = 8 ∧ bareDegree G x = 10) := fun h => hp (mem_filter.mpr ⟨hxH,h.1,h.2⟩)
      have hNo12 : bareDegree G x ≠ 12 := fun h => by
        have hc := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hxH h
        omega
      have hNo11 := hNoQ x hxH
      simp only [if_neg hp,add_zero]
      omega
  have hHighCap := sum_le_sum hCap
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,show S.card = 6 from hJ6,sum_boole] at hHighCap
  have hFilter : S.filter (· ∈ P) = S ∩ P := by ext x; simp
  rw [hFilter,hSP,hEq4] at hHighCap
  change (∑ x ∈ S, bareDegree G x) ≤ 6 * 9 + spokeDeficit G H J + 4 at hHighCap
  rw [hD2] at hHighCap
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hvJ := omitted_of_positive_low_contacts hJ (lt_of_lt_of_le (by decide : 0 < 6) hRet.ge)
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hBudget := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hBudget
  have hSize := (card_sdiff_add_card_inter J H).trans hJ12
  have hHigh60 : (∑ x ∈ S, bareDegree G x) = 60 := by omega
  refine ⟨J,hJ,hJ12,hJ6,hEq4,hER,hRet,hD2,hHigh60,hSp46,hExclusive,?_⟩
  intro w hwv
  by_cases hwJ : w ∈ J
  · have hEmpty : J.filter (Bare G w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxJ,hwx⟩ := mem_filter.mp hx
      exact hJ hwJ hxJ hwx.1.ne hwx.1
    change (J.filter (Bare G w)).card ≤ 2
    simp [hEmpty]
  · have hPair := sum_le_sum_of_subset_of_nonneg (s := ({v,w} : Finset (Fin 67))) (t := univ \ J)
      (f := fun x => bareContacts G J x - 2)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          · exact mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
          · exact mem_sdiff.mpr ⟨mem_univ _,hwJ⟩)
      (by intros; omega)
    simp [Ne.symm hwv] at hPair
    omega

#print axioms rank_twelve_eight_ten_isolate_terminal
end Erdos151.Order67
