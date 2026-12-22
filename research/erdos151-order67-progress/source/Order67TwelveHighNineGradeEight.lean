import Order67ElevenHighNineGradeEightBudget
import Order67ManyHighNineEightSix

/-! The grade-eight exclusion with twelve highs at ordinary independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem nine_retained_width_twelve_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 12) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hOrdLow : ∀ v ∈ H, ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v))
    {I : Finset (Fin 67)} {u : Fin 67} {r p : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H) (huI : u ∉ I)
    (hr : 2 ≤ r) (hKeep : r ≤ bareContacts G I u)
    (hPrivate : (oneContact G I (univ \ I)).card + p ≤ 18) :
    4 * r + p ≤ 28 := by
  let S := I ∩ H
  let F := ∑ v ∈ S, (8 - bareDegree G v)
  let q := bareContacts G (I \ H) u
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G I :=
    effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hQ : q ≤ ordinaryContacts G (I \ H) u := bare_contacts_le_ordinary_contacts _ _
  have hOrd := ordinary_low_contacts_lower_bound hI hLocal.1 (fun v _ => hDegree v)
    hu huI hQ (show (oneContact G I (univ \ I)).card + p ≤ 2 * I.card by rwa [hI9])
  rw [hH, hI9] at hOrd
  change 2 * 67 + 15 * S.card + p + q ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * 9 + 2 * 12 at hOrd
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hBarePart := bareContacts_partition (I := I) (H := H) (G := G) u
  change q + bareContacts G S u = bareContacts G I u at hBarePart
  have hHigh : bareContacts G S u ≤ S.card := card_filter_le _ _
  have hF : (∑ v ∈ S, bareDegree G v) + F = 8 * S.card := by
    dsimp [F]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (8 : Nat) := sum_congr rfl (fun v hv =>
        Nat.add_sub_of_le (hGrade v (mem_inter.mp hv).2))
      _ = _ := by simp [Nat.mul_comm]
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hSumLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hSumLow
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hUpper := sum_le_sum (s := S) (fun v hv => hOrdLow v (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hUpper
  change (∑ v ∈ S, ordinaryContacts G (lows H) v) ≤ S.card * 5 + 3 * F at hUpper
  omega

open Classical in
/-- At independence nine with twelve highs, the bare-degree-eight case fails
the retained-nine budget, including the improved budget after a private swap. -/
theorem nine_bare_grade_le_seven_of_twelve_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 12) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 7 := by
  by_contra! hLarge
  have hu8 : bareDegree G u = 8 := by have := hGrade u hu; omega
  have hOrdLow (v : Fin 67) (hv : v ∈ H) :
      ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) := by
    have hMin := hHigh v hv
    have hMax := hGrade v hv
    by_cases hv8 : bareDegree G v = 8
    · have hC := hSpokes v hv
      have hC5 : spokes G H v ≤ 5 := by
        by_contra! hCBig
        exact nine_grade_eight_six_spokes_impossible hG hNo14 hAlpha hLow
          (by rw [hH]; decide) hGrade hv hv8 (by omega)
      by_cases hv4 : 4 ≤ spokes G H v
      · have hEq : (lows H).filter (G.Adj v) = (lows H).filter (Bare G v) := by
          ext x
          constructor
          · intro hx
            obtain ⟨hxL, hxAdj⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨hxL, nine_grade_eight_low_extras_forbidden hG hNo14
              hAlpha hLow hv8 hv4 (Or.inr (mem_sdiff.mp hxL).2) hxAdj⟩
          · exact fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
        have hCard := congrArg Finset.card hEq
        change ordinaryContacts G (lows H) v = spokes G H v at hCard
        omega
      · have hContact := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le
          (G := G) (H := H) v
        change ordinaryContacts G (lows H) v + bareDegree G v ≤
          spokes G H v + G.degree v at hContact
        have := independence_nine_grade_eight_degree_le_ten hG hAlpha hv8
        omega
    · exact nine_ordinary_low_degree_of_grade_six_or_seven_of_grade_le_eight hG hNo14
        hAlpha hLow hGrade hSpokes (by omega)
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hMiss
    have hJ9 : J.card = 9 := by change (insert x A).card = 9; rw [card_insert_of_notMem hx, hA8]
    have hChain : EnlargementChain A J 1 := .step (by omega)
      (by rw [sdiff_eq_empty_iff_subset.mpr (subset_insert x A)]; simp) (.refl J)
    have huJ := (retained_center_contact hOld hJ hChain (by omega)).1
    have hKeep : 8 ≤ bareContacts G J u := by
      rw [← hA8]
      exact card_le_card (show A ⊆ J.filter (Bare G u) from fun v hv =>
        mem_filter.mpr ⟨mem_insert_of_mem hv, hOld v hv⟩)
    have hLocal := ordinary_local_of_maximum_independent hJ (hJ9.trans hAlpha.symm)
    have hPrivate := ordinary_private_budget_of_local (P := ∅) hG hLocal (empty_subset _) (by simp)
    change (oneContact G J (univ \ J)).card + (∅ : Finset (Fin 67)).card ≤ 2 * J.card at hPrivate
    have hPrivate18 : (oneContact G J (univ \ J)).card + 0 ≤ 18 := by
      simpa [hJ9] using hPrivate
    have hRow := nine_retained_width_twelve_highs hG hNo14 hH hAlpha hLow hGrade hOrdLow
      hJ hJ9 hu huJ (by decide : 2 ≤ 8) hKeep hPrivate18
    omega
  have hLocal : OrdinaryLocal G A := by
    refine ⟨hDom, ?_⟩
    intro a ha x y hx hy hxy
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
    change J.card = A.card + 1 at hSize
    have hJ9 : J.card = 9 := by omega
    have hLost : A \ J ⊆ {a} := by
      intro v hv
      apply mem_singleton.mpr
      by_contra hne
      exact (mem_sdiff.mp hv).2 (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨hne, (mem_sdiff.mp hv).1⟩)))
    have hLostOne := card_le_card hLost
    rw [card_singleton] at hLostOne
    have hChain : EnlargementChain A J 1 := .step hSize hLostOne (.refl J)
    obtain ⟨huJ, hKeep⟩ := retained_center_contact hOld hJ hChain (by omega)
    change A.card - 1 ≤ bareContacts G J u at hKeep
    have hPrivate := nine_private_count_after_pair_swap_le_sixteen hG hAlpha hA hA8 hDom
      ha hx hy hxy hMiss
    change (oneContact G J (univ \ J)).card ≤ 16 at hPrivate
    have hRow := nine_retained_width_twelve_highs hG hNo14 hH hAlpha hLow hGrade hOrdLow
      hJ hJ9 hu huJ (by decide : 2 ≤ 7) (by omega : 7 ≤ bareContacts G J u)
      (show (oneContact G J (univ \ J)).card + 2 ≤ 18 by omega)
    omega
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) hG hA hLocal
    (empty_subset _) (by simp) (fun v _ => hDegree v)
  have hFull : bareContacts G A u = 8 := by
    change (A.filter (Bare G u)).card = 8
    rw [filter_eq_self.mpr hOld, hA8]
  have hCharge := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huA⟩)
  omega

#print axioms nine_bare_grade_le_seven_of_twelve_highs

end Erdos151.Order67.ElevenHighThirteen
