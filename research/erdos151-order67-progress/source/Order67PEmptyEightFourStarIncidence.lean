import Order67PEmptyEightFourStarNoLowExcess

/-! Transfer zero terminal excess to omitted lows and record the four-star incidence step. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph

open Classical in
theorem four_star_zero_remaining_excess_bounds_omitted_low
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u y : Fin 67}
    (hRem : bareRemainingExcess G H J u = 0)
    (huH : u ∈ H) (huJ : u ∉ J) (hyH : y ∉ H) (hyJ : y ∉ J) :
    bareContacts G J y ≤ 2 := by
  let O : Finset (Fin 67) := (Finset.univ \ J).erase u
  let V : Finset (Fin 67) := (H \ J).erase u
  let f (x : Fin 67) := bareContacts G J x - 2
  let g (x : Fin 67) := bareContacts G (J ∩ H) x - 2
  have huO : u ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,huJ⟩
  have hVsub : V ⊆ O := by
    intro x hx
    obtain ⟨hne,hxHJ⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxH,hxJ⟩ := Finset.mem_sdiff.mp hxHJ
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxJ⟩⟩
  have hPoint (x : Fin 67) (hx : x ∈ V) : g x ≤ f x := by
    have hmono := Finset.card_le_card (Finset.filter_subset_filter (Bare G x)
      (Finset.inter_subset_left : J ∩ H ⊆ J))
    change bareContacts G (J ∩ H) x ≤ bareContacts G J x at hmono
    exact Nat.sub_le_sub_right hmono 2
  have hLe : (∑ x ∈ V, g x) ≤ ∑ x ∈ V, f x :=
    Finset.sum_le_sum hPoint
  have hVleO : (∑ x ∈ V, f x) ≤ ∑ x ∈ O, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hVsub (fun _ _ _ => Nat.zero_le _)
  have hRemEq : (∑ x ∈ O, f x) = ∑ x ∈ V, g x := by
    change (∑ x ∈ O, f x) - (∑ x ∈ V, g x) = 0 at hRem
    omega
  have hSplit : (∑ x ∈ V, f x) + (∑ x ∈ O \ V, f x) = ∑ x ∈ O, f x := by
    have hs := Finset.sum_sdiff (f := f) hVsub
    omega
  have hyO : y ∈ O := by
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hyJ⟩⟩
    intro h
    subst y
    exact hyH huH
  have hyNotV : y ∉ V := by
    intro hyV
    exact hyH (Finset.mem_sdiff.mp (Finset.mem_erase.mp hyV).2).1
  have hyRest : y ∈ O \ V := Finset.mem_sdiff.mpr ⟨hyO,hyNotV⟩
  by_contra hgt
  have hPos : 0 < f y := by dsimp [f]; omega
  have hRestPos : 0 < ∑ x ∈ O \ V, f x := by
    have hsingle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hyRest
    omega
  rw [hRemEq] at hSplit
  omega

open Classical in
theorem four_star_terminal_low_contact_contradiction
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    (P : Fin 4 → Finset (Fin 67))
    (hUP : ∀ i, P i ⊆ U)
    (hPairCard : ∀ i, (P i).card = 2)
    (hPairDisjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hCover : ∀ x ∈ U, ∃! i : Fin 4, x ∈ P i)
    (hTerminal : ∀ i : Fin 4, ∃ J : Finset (Fin 67), ∃ m : Fin 67,
      G.IsIndepSet J ∧ m ∈ H ∧ m ∉ J ∧ U \ P i ⊆ J ∧
      bareRemainingExcess G H J m = 0)
    (hTriple : ∃ y ∉ H, 3 ≤ bareContacts G U y) : False := by
  obtain ⟨y,hyH,hyTriple⟩ := hTriple
  let F := U.filter (Bare G y)
  obtain ⟨T,hTF,hTcard⟩ := exists_subset_card_eq (show 3 ≤ F.card by
    change 3 ≤ bareContacts G U y
    exact hyTriple)
  have hTsubU : T ⊆ U := (Finset.Subset.trans hTF (Finset.filter_subset _ _))
  have hOwnerMissing : ∃ i : Fin 4, ∀ x ∈ T, x ∉ P i := by
    by_contra hNone
    push_neg at hNone
    let f (i : Fin 4) : {x // x ∈ T} :=
      ⟨Classical.choose (hNone i), (Classical.choose_spec (hNone i)).1⟩
    have hfT (i : Fin 4) : (f i).val ∈ P i := (Classical.choose_spec (hNone i)).2
    have hfInj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hSame : (f i).val = (f j).val := congrArg Subtype.val hij
      have hDis := Finset.disjoint_left.mp (hPairDisjoint i j hne)
      have hCommon : (f i).val ∈ P j := hSame ▸ hfT j
      exact hDis (hfT i) hCommon
    have hCard := Fintype.card_le_of_injective f hfInj
    have hTsubtype : Fintype.card {x // x ∈ T} = T.card := by simp
    rw [hTsubtype,hTcard] at hCard
    exact (by decide : ¬ Fintype.card (Fin 4) ≤ 3) (by simpa using hCard)
  obtain ⟨i,hiMiss⟩ := hOwnerMissing
  obtain ⟨J,m,hJ,hmH,hmJ,hSelect,hRem⟩ := hTerminal i
  have hTSelect : T ⊆ J := by
    intro x hx
    have hxU := hTsubU hx
    have hxNotPair : x ∉ P i := hiMiss x hx
    exact hSelect (Finset.mem_sdiff.mpr ⟨hxU,hxNotPair⟩)
  have hyJ : y ∉ J := by
    intro hyJ
    obtain ⟨x,hxT⟩ := (Finset.card_pos.mp (by rw [hTcard]; decide))
    have hxJ := hTSelect hxT
    have hBare := (Finset.mem_filter.mp (hTF hxT)).2
    exact hJ hyJ hxJ hBare.1.ne hBare.1
  have hLowCap := four_star_zero_remaining_excess_bounds_omitted_low hRem
    hmH hmJ hyH hyJ
  have hBareSub : T ⊆ J.filter (Bare G y) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hTSelect hx,(Finset.mem_filter.mp (hTF hx)).2⟩
  have hLower : 3 ≤ bareContacts G J y := by
    calc
      3 = T.card := hTcard.symm
      _ ≤ (J.filter (Bare G y)).card := Finset.card_le_card hBareSub
  omega

end Erdos151.Order67.ThirteenHighThirteen
