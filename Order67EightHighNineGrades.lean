import Order67SevenLowSpokes
import Order67OrdinaryTerminalBudget

/-! Bare-grade restrictions for eight highs at ordinary independence nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem eight_highs_centered_nine_budget {G : SimpleGraph (Fin 67)}
    {H I : Finset (Fin 67)} {u : Fin 67} (hH : H.card = 8)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hFloor : 52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    let S := I ∩ H
    let q := bareContacts G (I \ H) u
    S.card + q ≤ 9 ∧
      (S.card + q = 9 → (∀ x ∈ S, bareContacts G (univ \ H) x = 6) ∧
        ∀ y ∈ (H \ I).erase u, 2 ≤ bareContacts G S y) := by
  dsimp only
  let charge (y : Fin 67) := if y ∈ ({u} : Finset (Fin 67)) then bareContacts G (I \ H) y
    else 2 - bareContacts G (I ∩ H) y
  have hBudget := bare_packing_marked_cap (H := H) {u} hI (fun x hx => hLow x (mem_sdiff.mp hx).2)
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ H \ I, charge y) ≤ _ at hBudget
  have hOutCharge : (∑ y ∈ H \ I, charge y) = bareContacts G (I \ H) u +
      ∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y) := by
    rw [← sum_erase_add _ _ hu, add_comm]
    have hU : charge u = bareContacts G (I \ H) u := by simp [charge]
    rw [hU]
    congr 1
    exact sum_congr rfl fun y hy => by simp [charge, ne_of_mem_erase hy]
  rw [hOutCharge] at hBudget
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hPart : (I \ H).card + (I ∩ H).card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have hHighPart : (H \ I).card + (I ∩ H).card = 8 := by
    simp [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hSum : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) ≤ 6 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx => hSpokes x (mem_inter.mp hx).2)
  constructor
  · omega
  · intro hEq
    have hSumEq : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) = 6 * (I ∩ H).card := by omega
    have hShortage : (∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y)) = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro x hx
      have hAtMost := hSpokes x (mem_inter.mp hx).2
      have hElse : (∑ y ∈ (I ∩ H).erase x, bareContacts G (univ \ H) y) ≤ 6 * ((I ∩ H).erase x).card := by
        simpa [Nat.mul_comm] using (sum_le_sum (s := (I ∩ H).erase x) fun y hy =>
          hSpokes y (mem_inter.mp (mem_of_mem_erase hy)).2)
      rw [card_erase_of_mem hx] at hElse
      have hSplit := sum_erase_add (I ∩ H) (bareContacts G (univ \ H)) hx
      have hPositive := card_pos.mpr ⟨x, hx⟩
      omega
    · intro y hy
      have := single_le_sum (s := (H \ I).erase u) (f := fun z => 2 - bareContacts G (I ∩ H) z)
        (fun _ _ => Nat.zero_le _) hy
      omega


end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Equality at a grade-nine center forces all selected highs to have six
low spokes and every other omitted high to meet at least two selected highs. -/
theorem eight_high_grade_nine_centered_shape {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {u : Fin 67} (hH : H.card = 8) (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hu9 : bareDegree G u = 9) :
    let S := (univ.filter (Bare G u)) ∩ H
    (∀ x ∈ S, bareContacts G (univ \ H) x = 6) ∧
      ∀ y ∈ H \ insert u S, 2 ≤ bareContacts G S y := by
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  have huH : u ∈ H := by
    by_contra hu
    have h := hLow u hu
    omega
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBudget := eight_highs_centered_nine_budget hH hLow hSpokes hB hB9
    (mem_sdiff.mpr ⟨huH, huB⟩) (hFloor B hB hB9)
  have hContact : bareContacts G (B \ H) u = (B \ H).card := by
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hPart := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hPart
  change S.card + bareContacts G (B \ H) u ≤ 9 ∧ _ at hBudget
  have hEq : S.card + bareContacts G (B \ H) u = 9 := by omega
  have hShape := hBudget.2 hEq
  refine ⟨hShape.1, ?_⟩
  intro y hy
  obtain ⟨hyH, hyOut⟩ := mem_sdiff.mp hy
  have hyB : y ∉ B := by
    intro hyB
    exact hyOut (mem_insert_of_mem (mem_inter.mpr ⟨hyB, hyH⟩))
  have hyu : y ≠ u := fun h => hyOut (h ▸ mem_insert_self _ _)
  exact hShape.2 y (mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩)

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- A seven-set in a sixty-vertex induced graph can be enlarged while
retaining its distinguished anchor when the other six anchors have internal
degree at most twelve and the distinguished anchor has degree at most ten. -/
theorem retained_anchor_induced_enlargement {G : SimpleGraph (Fin 67)}
    {K A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK60 : K.card = 60) (hA : G.IsIndepSet A)
    (hAK : A ⊆ K) (hA7 : A.card = 7) (huA : u ∈ A)
    (hCenter : ordinaryContacts G K u ≤ 10)
    (hOther : ∀ x ∈ A.erase u, ordinaryContacts G K x ≤ 12) :
    ∃ J : Finset (Fin 67), J ⊆ K ∧ G.IsIndepSet J ∧ J.card = 8 ∧
      u ∈ J ∧ (A \ J).card ≤ 1 := by
  by_contra hNo
  have hDom (x : Fin 67) (hx : x ∈ K \ A) : 0 < ordinaryContacts G A x := by
    by_contra! hZero
    have hMiss (y : Fin 67) (hy : y ∈ A) : ¬ G.Adj x y := by
      intro hxy
      have hPos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
      omega
    have hxOut := (mem_sdiff.mp hx).2
    have hSub : A \ insert x A = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNo ⟨insert x A, insert_subset (mem_sdiff.mp hx).1 hAK,
      indep_insert_of_misses hA hMiss, by rw [card_insert_of_notMem hxOut, hA7],
      mem_insert_of_mem huA, by simp [hSub]⟩
  have hFiber (a : Fin 67) (ha : a ∈ A.erase u) :
      G.IsClique (fiber G A (K \ A) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have haA := mem_of_mem_erase ha
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA haA (fiber_private hx hxOut)
      (fiber_private hy hyOut) hxy hMiss
    change G.IsIndepSet J at hJ
    change J.card = A.card + 1 at hSize
    have hJK : J ⊆ K := insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
      (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hAK))
    have huJ : u ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huA⟩))
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hne
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzA⟩)))
    exact hNo ⟨J, hJK, hJ, by omega,
      huJ, by simpa using card_le_card hLost⟩
  have hInc := induced_incidence_bound hA hAK hDom
  let P := oneContact G A (K \ A)
  have hCenterFiber : (fiber G A (K \ A) u).card ≤ ordinaryContacts G K u := by
    have hSub : fiber G A (K \ A) u ⊆ K.filter (G.Adj u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
    exact card_le_card hSub
  have hOtherFiber : ∀ x ∈ A.erase u, (fiber G A (K \ A) x).card ≤ 2 := by
    intro x hx
    exact fiber_card_le_two hG (hFiber x hx)
  have hPrivate : P.card ≤ 12 + 10 := by
    rw [← sum_fiber_sizes]
    have hErase := sum_le_sum (s := A.erase u) hOtherFiber
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (fun x => (fiber G A (K \ A) x).card) huA
    omega
  have hTotal : (∑ x ∈ A, ordinaryContacts G K x) ≤ 82 := by
    have hErase := sum_le_sum (s := A.erase u) hOther
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (ordinaryContacts G K) huA
    omega
  change 2 * (K.card - A.card) ≤ (∑ x ∈ A, ordinaryContacts G K x) + P.card at hInc
  rw [hK60, hA7] at hInc
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.eight_highs_centered_nine_budget
#print axioms Erdos151.Order67.eight_high_grade_nine_centered_shape
#print axioms Erdos151.Order67.retained_anchor_induced_enlargement

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem eight_high_total_bare_degree_eq_low_add_high {G : SimpleGraph (Fin 67)}
    (H : Finset (Fin 67)) (x : Fin 67) :
    bareDegree G x = bareContacts G (univ \ H) x + bareContacts G H x := by
  simpa [bareDegree, bareContacts] using
    (bareContacts_partition (I := univ) (H := H) (G := G) x).symm

open Classical in
/-- A grade-nine center has at least four high bare neighbors; all of them
have six low spokes. -/
theorem eight_high_grade_nine_four_peers {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {u : Fin 67} (hH : H.card = 8) (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hu9 : bareDegree G u = 9) :
    let S := (univ.filter (Bare G u)) ∩ H
    4 ≤ S.card ∧ ∀ x ∈ S, bareContacts G (univ \ H) x = 6 := by
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  let O := H \ insert u S
  have huH : u ∈ H := by
    by_contra hu
    have h := hLow u hu
    omega
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have huS : u ∉ S := fun h => huB (mem_inter.mp h).1
  have hShape := eight_high_grade_nine_centered_shape hH hAlpha hLow hSpokes hFloor hu9
  change (∀ x ∈ S, bareContacts G (univ \ H) x = 6) ∧
    (∀ y ∈ O, 2 ≤ bareContacts G S y) at hShape
  have hOCard : O.card + (S.card + 1) = 8 := by
    have hIn : insert u S ⊆ H := insert_subset huH inter_subset_right
    have hSum := card_sdiff_add_card_inter H (insert u S)
    rw [inter_eq_right.mpr hIn, card_insert_of_notMem huS, hH] at hSum
    exact hSum
  have hUpper (x : Fin 67) (hx : x ∈ S) : bareContacts G O x ≤ 2 := by
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hz1, hz2⟩ => hux.2 ⟨z, hz2, hz1⟩⟩
    have hContact : 0 < bareContacts G (H ∩ insert u S) x :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_inter.mpr ⟨huH, mem_insert_self _ _⟩, hxu⟩⟩
    have hDegrees := eight_high_total_bare_degree_eq_low_add_high (G := G) H x
    have hPartition : bareContacts G O x + bareContacts G (H ∩ insert u S) x = bareContacts G H x :=
      bareContacts_partition x
    have hSpoke := hShape.1 x hx
    have hGrade := bare_degree_le_independence_number G x
    rw [hAlpha] at hGrade
    omega
  have hSumUpper : (∑ x ∈ S, bareContacts G O x) ≤ 2 * S.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := S) hUpper)
  have hSumLower : 2 * O.card ≤ ∑ y ∈ O, bareContacts G S y := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := O) hShape.2)
  rw [← sum_bareContacts_comm S O] at hSumLower
  exact ⟨by change 4 ≤ S.card; omega, hShape.1⟩

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A grade-nine center has at least five high bare neighbors, all of
bare grade at most eight. -/
theorem eight_high_grade_nine_five_peers {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {u : Fin 67} (hH : H.card = 8) (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hu9 : bareDegree G u = 9) :
    let S := (univ.filter (Bare G u)) ∩ H
    5 ≤ S.card ∧ ∀ x ∈ S, bareDegree G x ≤ 8 := by
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  let O := H \ insert u S
  have huH : u ∈ H := by
    by_contra hu
    have h := hLow u hu
    omega
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have huS : u ∉ S := fun h => huB (mem_inter.mp h).1
  have hShape := eight_high_grade_nine_centered_shape hH hAlpha hLow hSpokes hFloor hu9
  change (∀ x ∈ S, bareContacts G (univ \ H) x = 6) ∧
    (∀ y ∈ O, 2 ≤ bareContacts G S y) at hShape
  have hGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 := by
    by_contra! hLarge
    have hUpper := bare_degree_le_independence_number G x
    have hx9 : bareDegree G x = 9 := by omega
    have hFour := (eight_high_grade_nine_four_peers hH hAlpha hLow hSpokes hFloor hx9).1
    have hEq : (univ.filter (Bare G x)) ∩ H = H.filter (Bare G x) := by
      ext z
      simp [and_comm]
    rw [hEq] at hFour
    change 4 ≤ bareContacts G H x at hFour
    have hSpoke := hShape.1 x hx
    have hSplit := eight_high_total_bare_degree_eq_low_add_high (G := G) H x
    omega
  have hOCard : O.card + (S.card + 1) = 8 := by
    have hIn : insert u S ⊆ H := insert_subset huH inter_subset_right
    have hSum := card_sdiff_add_card_inter H (insert u S)
    rw [inter_eq_right.mpr hIn, card_insert_of_notMem huS, hH] at hSum
    exact hSum
  have hUpper (x : Fin 67) (hx : x ∈ S) : bareContacts G O x ≤ 1 := by
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hz1, hz2⟩ => hux.2 ⟨z, hz2, hz1⟩⟩
    have hContact : 0 < bareContacts G (H ∩ insert u S) x :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_inter.mpr ⟨huH, mem_insert_self _ _⟩, hxu⟩⟩
    have hDegrees := eight_high_total_bare_degree_eq_low_add_high (G := G) H x
    have hPartition : bareContacts G O x + bareContacts G (H ∩ insert u S) x = bareContacts G H x :=
      bareContacts_partition x
    have hSpoke := hShape.1 x hx
    have hGradeX := hGrade x hx
    omega
  have hSumUpper : (∑ x ∈ S, bareContacts G O x) ≤ S.card := by
    simpa using (sum_le_sum (s := S) hUpper)
  have hSumLower : 2 * O.card ≤ ∑ y ∈ O, bareContacts G S y := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := O) hShape.2)
  rw [← sum_bareContacts_comm S O] at hSumLower
  exact ⟨by change 5 ≤ S.card; omega, hGrade⟩

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A grade-nine vertex is ordinary-pure: an extra ordinary neighbor would
extend its maximum bare neighborhood. -/
theorem independence_nine_grade_nine_pure {G : SimpleGraph (Fin 67)} {u : Fin 67}
    (hAlpha : G.indepNum = 9) (hu9 : bareDegree G u = 9) :
    ∀ x, G.Adj u x → Bare G u x := by
  intro x hux
  by_contra hNot
  let B := univ.filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have hxOut : x ∉ B := by
    intro hx
    exact hNot (mem_filter.mp hx).2
  have hMiss (y : Fin 67) (hy : y ∈ B) : ¬ G.Adj x y := by
    intro hxy
    exact (mem_filter.mp hy).2.2 ⟨x, hux.symm, hxy⟩
  have hI := indep_insert_of_misses hB hMiss
  have hCard := hI.card_le_indepNum
  rw [card_insert_of_notMem hxOut, hB9, hAlpha] at hCard
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- In a 60-vertex induced graph, a maximum independent eight containing
an anchor with independent internal neighborhood has at least 89 contacts. -/
theorem induced_eight_contacts_ge_89_of_independent_anchor_link
    {G : SimpleGraph (Fin 67)} {K J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK60 : K.card = 60)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8) (huJ : u ∈ J)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hLink : G.IsIndepSet (K.filter (G.Adj u) : Finset (Fin 67))) :
    89 ≤ ∑ x ∈ J, ordinaryContacts G K x := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hInc := induced_incidence_bound hJ hJK hDom
  have hCenter : (fiber G J (K \ J) u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hxK : x ∈ K.filter (G.Adj u) :=
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
    have hyK : y ∈ K.filter (G.Adj u) :=
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1, (fiber_contact hy).2.symm⟩
    exact hLink hxK hyK hne (hFib u huJ hx hy hne)
  have hOther : ∀ x ∈ J.erase u, (fiber G J (K \ J) x).card ≤ 2 := by
    intro x hx
    exact fiber_card_le_two hG (hFib x (mem_of_mem_erase hx))
  have hPrivate : (oneContact G J (K \ J)).card ≤ 15 := by
    rw [← sum_fiber_sizes]
    have hErase := sum_le_sum (s := J.erase u) hOther
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => (fiber G J (K \ J) x).card) huJ
    omega
  rw [hK60, hJ8] at hInc
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.eight_high_grade_nine_four_peers
#print axioms Erdos151.Order67.eight_high_grade_nine_five_peers
#print axioms Erdos151.Order67.independence_nine_grade_nine_pure
#print axioms Erdos151.Order67.induced_eight_contacts_ge_89_of_independent_anchor_link

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- The grade-nine induced-row upper ledger: a seven-low-plus-center row
whose marked high has five low contacts and whose center-nonneighbor highs
all meet the row has at most 88 internal contacts. -/
theorem eight_high_induced_row_contacts_upper
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p : Fin 67}
    (hH8 : H.card = 8) (huH : u ∈ H) (hpH : p ∈ H) (hup : G.Adj u p)
    (hDegree : ∀ v, G.degree v ≤ 13)
    (hJ8 : J.card = 8) (huJ : u ∈ J)
    (hJL : J ⊆ (univ \ H) ∪ {u})
    (hP : 5 ≤ ordinaryContacts G (J.erase u) p)
    (hMeet : ∀ v ∈ H.erase u, ¬ G.Adj u v → 0 < ordinaryContacts G J v) :
    (∑ x ∈ J, ordinaryContacts G ((univ \ H) ∪ {u}) x) ≤ 79 + G.degree u := by
  let D := H.erase u
  let K := (univ \ H) ∪ {u}
  let W := J.erase u
  let E := D.filter fun v => ¬ G.Adj u v
  have hD7 : D.card = 7 := by simp [D, card_erase_of_mem huH, hH8]
  have hW7 : W.card = 7 := by simp [W, card_erase_of_mem huJ, hJ8]
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.ne.symm, hpH⟩
  have hpE : p ∉ E := by simp [E, hup]
  have hCenterSplit : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
    have hKD : K = univ \ D := by
      ext x
      simp [K, D] <;> tauto
    rw [hKD]
    exact ordinary_degree_high_low_partition G D u
  have hOther (v : Fin 67) (hv : v ∈ E) : 1 ≤ ordinaryContacts G W v := by
    have hvD := (mem_filter.mp hv).1
    have hMiss := (mem_filter.mp hv).2
    obtain ⟨x, hx⟩ := card_pos.mp (hMeet v hvD hMiss)
    obtain ⟨hxJ, hvx⟩ := mem_filter.mp hx
    have hxu : x ≠ u := fun h => hMiss (h ▸ hvx.symm)
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, hxJ⟩, hvx⟩⟩
  have hContactLower : 5 + E.card ≤ ∑ v ∈ D, ordinaryContacts G W v := by
    have hE : E ⊆ D := filter_subset _ _
    have hY : insert p E ⊆ D := insert_subset hpD hE
    have hP' : 5 ≤ ordinaryContacts G W p := hP
    have hSumE : E.card ≤ ∑ v ∈ E, ordinaryContacts G W v := by
      simpa using (sum_le_sum (s := E) hOther)
    have hMonotone := sum_le_sum_of_subset_of_nonneg hY
      (f := ordinaryContacts G W) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hpE] at hMonotone
    omega
  have hCross : (∑ x ∈ W, ordinaryContacts G D x) = ∑ v ∈ D, ordinaryContacts G W v := by
    calc
      _ = ∑ x ∈ W, (D.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ D, (W.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (W.bipartiteBelow G.Adj v).card = (W.filter (G.Adj v)).card
        congr 1
        ext x
        simp [G.adj_comm v x]
  have hWTotal : (∑ x ∈ W, G.degree x) ≤ 91 := by
    have h := sum_le_sum (s := W) (fun x _ => hDegree x)
    simpa [hW7] using h
  have hWPart : (∑ x ∈ W, ordinaryContacts G K x) +
      (∑ x ∈ W, ordinaryContacts G D x) = ∑ x ∈ W, G.degree x := by
    have hKD : K = univ \ D := by
      ext x
      simp [K, D] <;> tauto
    rw [hKD, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  have hEPart := card_filter_add_card_filter_not (s := D) (G.Adj u)
  change (D.filter (G.Adj u)).card + E.card = D.card at hEPart
  rw [hD7] at hEPart
  change ordinaryContacts G D u + E.card = 7 at hEPart
  have hSum := sum_erase_add J (ordinaryContacts G K) huJ
  change (∑ x ∈ W, ordinaryContacts G K x) + ordinaryContacts G K u =
    ∑ x ∈ J, ordinaryContacts G K x at hSum
  rw [hCross] at hWPart
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 79 + G.degree u
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- At independence nine, the graph induced by the lows and one high has
independence at most eight. -/
theorem low_plus_one_high_independence_le_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hJ : G.IsIndepSet J) (hSub : J ⊆ (univ \ H) ∪ {u}) : J.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨I, hIJ, hI9⟩ := exists_subset_card_eq (show 9 ≤ J.card by omega)
  have hI := hJ.mono (coe_subset.mpr hIJ)
  have hWidth : (I ∩ H).card ≤ 1 := by
    have hOne : I ∩ H ⊆ {u} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp (hSub (hIJ hxI)) with hxLow | hxu
      · exact ((mem_sdiff.mp hxLow).2 hxH).elim
      · exact hxu
    simpa using card_le_card hOne
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hBound := hFloor I hI hI9
  omega

open Classical in
/-- A pure vertex has ordinary degree equal to bare degree. -/
theorem pure_vertex_degree_eq_bare_degree {G : SimpleGraph (Fin 67)} {u : Fin 67}
    (hPure : ∀ x, G.Adj u x → Bare G u x) : G.degree u = bareDegree G u := by
  rw [← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext x
  simp only [mem_neighborFinset, bareDegree, mem_filter, mem_univ, true_and]
  exact ⟨hPure x, And.left⟩

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- An induced eight retaining six bare contacts at an omitted high meets
every further omitted high in the ordinary graph. -/
theorem eight_high_induced_eight_meets_omitted_highs_of_six_contacts
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p : Fin 67}
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (huH : u ∈ H) (huJ : u ∈ J) (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hSub : J ⊆ (univ \ H) ∪ {u})
    (hpJ : p ∉ J) (hContact : 6 ≤ bareContacts G J p) :
    ∀ v ∈ H \ J, 0 < ordinaryContacts G J v := by
  intro v hv
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hvx
    have h : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
    omega
  have hvJ := (mem_sdiff.mp hv).2
  have hvp : v ≠ p := by
    intro hvp
    subst v
    have hPos : 0 < (J.filter (Bare G p)).card := by change 0 < bareContacts G J p; omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    exact hMiss x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvJ, hJ8]
  have hpI : p ∉ I := by simp [I, hvp.symm, hpJ]
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hBound : I ∩ H ⊆ {u, v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · simp
      · rcases mem_union.mp (hSub hxJ) with hxLow | hxu
        · exact ((mem_sdiff.mp hxLow).2 hxH).elim
        · have hxEq := mem_singleton.mp hxu
          subst x
          simp
    exact (card_le_card hBound).trans card_le_two
  have hRetained : 6 ≤ bareContacts G I p := by
    have hBound : J.filter (Bare G p) ⊆ I.filter (Bare G p) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have h := card_le_card hBound
    change bareContacts G J p ≤ bareContacts G I p at h
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hBound := hFloor I hI hI9
  have hExcess := single_le_sum (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpI⟩)
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- At eight highs and independence nine, grade nine is impossible. -/
theorem eight_highs_bare_degree_le_eight_of_six_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 8)
    (hAlpha : G.indepNum = 9) (hDegree : ∀ x, G.degree x ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) (u : Fin 67) :
    bareDegree G u ≤ 8 := by
  by_contra! hBig
  have hCap := bare_degree_le_independence_number G u
  have hu9 : bareDegree G u = 9 := by omega
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  have hPure := independence_nine_grade_nine_pure hAlpha hu9
  have hU9 : G.degree u = 9 := by rw [pure_vertex_degree_eq_bare_degree hPure, hu9]
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  have hShape := eight_high_grade_nine_five_peers hH hAlpha hLow hSpokes hFloor hu9
  change 5 ≤ S.card ∧ _ at hShape
  obtain ⟨p, hpS⟩ := card_pos.mp (show 0 < S.card by omega)
  have hpH := (mem_inter.mp hpS).2
  have hup : Bare G u p := (mem_filter.mp (mem_inter.mp hpS).1).2
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  have hSix := (eight_high_grade_nine_centered_shape hH hAlpha hLow hSpokes hFloor hu9).1 p hpS
  let L := (univ : Finset (Fin 67)) \ H
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hSix
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hpK : p ∉ K := by
    intro hp
    rcases mem_union.mp hp with hpL | hpu'
    · exact (mem_sdiff.mp hpL).2 hpH
    · exact hup.1.ne (mem_singleton.mp hpu').symm
  have hK60 : K.card = 60 := by
    have hD7 : (H.erase u).card = 7 := by rw [card_erase_of_mem huH, hH]
    have hKD : K = univ \ H.erase u := by
      ext x
      simp [K, L] <;> tauto
    rw [hKD]
    simp [card_sdiff, hD7]
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := by
    intro hux
    exact hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _))
    (hCL.trans (subset_union_left))
  have hA7 : A.card = 7 := by simp [A, card_insert_of_notMem huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 10 := by
    have hSub : K.filter (G.Adj u) ⊆ G.neighborFinset u := by
      intro x hx
      exact (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree, hU9] at h
    exact h.trans (by decide)
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := by
      have hxA := (mem_erase.mp hx).2
      rcases mem_insert.mp hxA with hxu | hxC
      · exact ((mem_erase.mp hx).1 hxu).elim
      · exact hxC
    have hxp : G.Adj x p := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    have hd := hDegree x
    change (K.filter (G.Adj x)).card ≤ 12
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement hG hK60 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have h := card_sdiff_add_card_inter C J; omega
  have hpJ : p ∉ J := fun hpJ => hpK (hJK hpJ)
  have hContact : 6 ≤ bareContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hpu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have huOut : u ∉ C ∩ J := fun h => huC (mem_inter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem huOut] at h
    change _ ≤ bareContacts G J p at h
    omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    low_plus_one_high_independence_le_eight hAlpha hLow hFloor hT hTK
  have hLink : G.IsIndepSet (K.filter (G.Adj u) : Finset (Fin 67)) := by
    have hSub : K.filter (G.Adj u) ⊆ univ.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, hPure x (mem_filter.mp hx).2⟩
    exact (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hLower := induced_eight_contacts_ge_89_of_independent_anchor_link hG hK60 hJ hJK hJ8 huJ hMax hLink
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    have hSub : C ∩ J ⊆ (J.erase u).filter (G.Adj p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), (mem_inter.mp hx).2⟩,
        (mem_filter.mp hxC).2.1⟩
    exact hRetain.trans (card_le_card hSub)
  have hMeet (v : Fin 67) (hv : v ∈ H.erase u) (hMissUV : ¬ G.Adj u v) :
      0 < ordinaryContacts G J v := by
    have hvJ : v ∉ J := by
      intro hvJ
      rcases mem_union.mp (hJK hvJ) with hvL | hvU
      · exact (mem_sdiff.mp hvL).2 (mem_of_mem_erase hv)
      · exact (ne_of_mem_erase hv) (mem_singleton.mp hvU)
    exact eight_high_induced_eight_meets_omitted_highs_of_six_contacts hAlpha hLow hFloor
      huH huJ hJ hJ8 hJK hpJ hContact v (mem_sdiff.mpr ⟨mem_of_mem_erase hv, hvJ⟩)
  have hUpper := eight_high_induced_row_contacts_upper hH huH hpH hup.1 hDegree hJ8 huJ hJK hP hMeet
  rw [hU9] at hUpper
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 88 at hUpper
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.eight_highs_bare_degree_le_eight_of_six_low_spokes

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- At independence nine, a grade-eight vertex has ordinary degree at most
ten: its extra neighbors form a clique in its triangle-free link. -/
theorem independence_nine_grade_eight_degree_le_ten
    {G : SimpleGraph (Fin 67)} {u : Fin 67} (hG : G.CliqueFree 4)
    (hAlpha : G.indepNum = 9) (hu8 : bareDegree G u = 8) : G.degree u ≤ 10 := by
  let B := univ.filter (Bare G u)
  let N := G.neighborFinset u
  let E := N \ B
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB8 : B.card = 8 := hu8
  have hBN : B ⊆ N := fun x hx => (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2.1
  have hExtraMiss (x : Fin 67) (hx : x ∈ E) (y : Fin 67) (hy : y ∈ B) : ¬ G.Adj x y := by
    intro hxy
    have hux := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
    exact (mem_filter.mp hy).2.2 ⟨x, hux.symm, hxy⟩
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxB := (mem_sdiff.mp hx).2
    have hyB := (mem_sdiff.mp hy).2
    have hyInd := indep_insert_of_misses hB (hExtraMiss y hy)
    have hInd : G.IsIndepSet (insert x (insert y B) : Finset (Fin 67)) :=
      indep_insert_of_misses hyInd (by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hMiss
        · exact hExtraMiss x hx z hz)
    have hxOut : x ∉ insert y B := by simp [hxy, hxB]
    have hCard := hInd.card_le_indepNum
    rw [card_insert_of_notMem hxOut, card_insert_of_notMem hyB, hB8, hAlpha] at hCard
    omega
  have hE : E.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hTri : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hTE), hT3⟩
    exact hG _ (hTri.insert (a := u) fun x hx => (G.mem_neighborFinset u x).mp ((mem_sdiff.mp (hTE hx)).1))
  have hPart := card_sdiff_add_card_inter N B
  rw [inter_eq_right.mpr hBN, hB8] at hPart
  change E.card + 8 = G.degree u at hPart
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- Under the grade-eight bound every low-plus-one-high independent eight
meets each omitted high. -/
theorem grade_eight_induced_eight_meets_omitted_highs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v, bareDegree G v ≤ 8)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hSub : J ⊆ (univ \ H) ∪ {u}) :
    ∀ v ∈ H \ J, 0 < ordinaryContacts G J v := by
  intro v hv
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hvx
    have h : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
    omega
  have hvJ := (mem_sdiff.mp hv).2
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvJ, hJ8]
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hBound : I ∩ H ⊆ {u, v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · simp
      · rcases mem_union.mp (hSub hxJ) with hxLow | hxu
        · exact ((mem_sdiff.mp hxLow).2 hxH).elim
        · have hxEq := mem_singleton.mp hxu
          subst x
          simp
    exact (card_le_card hBound).trans card_le_two
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 8)
    (fun v _ => hGrade v)
  have hPart := card_sdiff_add_card_inter I H
  have hBound := hFloor I hI hI9
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- A high with a unique contact to an induced independent eight must see
each private holder of that anchor if every rotated eight meets it. -/
theorem induced_eight_singleton_high_sees_holder
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {a v x : Fin 67}
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8) (ha : a ∈ J)
    (hv : v ∈ fiber G J D a) (hvOut : v ∉ J)
    (hx : x ∈ fiber G J (K \ J) a)
    (hMeet : ∀ T ⊆ K, G.IsIndepSet T → T.card = 8 → 0 < ordinaryContacts G T v) :
    G.Adj v x := by
  let T := insert x (J.erase a)
  have hxK := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
  obtain ⟨hT, hSize⟩ := swap_one hJ ha (fiber_private hx hxOut)
  have hTK : T ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
  obtain ⟨y, hy⟩ := card_pos.mp (hMeet T hTK hT (hSize.trans hJ8))
  obtain ⟨hyT, hvy⟩ := mem_filter.mp hy
  rcases mem_insert.mp hyT with rfl | hyJ
  · exact hvy
  · exact ((fiber_private hv hvOut).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- Five singleton highs at one deficient private fiber contradict
independence nine by a simultaneous three-high replacement. -/
theorem induced_eight_singleton_rotation_impossible
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {p : Fin 67}
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 9)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hDis : Disjoint D K) (hD7 : D.card = 7)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hMeet : ∀ T ⊆ K, G.IsIndepSet T → T.card = 8 →
      ∀ v ∈ D, 0 < ordinaryContacts G T v)
    (hQ : 15 ≤ (oneContact G J (K \ J)).card)
    (hTotal : (∑ v ∈ D, ordinaryContacts G J v) ≤ 13)
    (hpD : p ∈ D) (hpSix : 6 ≤ ordinaryContacts G J p) : False := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨_, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hFiberCap (a : Fin 67) (ha : a ∈ J) : (fiber G J (K \ J) a).card ≤ 2 :=
    fiber_card_le_two hG (hFib a ha)
  let S := D.filter fun v => ordinaryContacts G J v = 1
  have hpS : p ∉ S := by simp [S]; omega
  have hEach (v : Fin 67) (hv : v ∈ D.erase p) :
      2 ≤ ordinaryContacts G J v + (if ordinaryContacts G J v = 1 then 1 else 0) := by
    have hPositive := hMeet J hJK hJ hJ8 v (mem_of_mem_erase hv)
    split <;> omega
  have hOthers := sum_le_sum (s := D.erase p) hEach
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hOthers
  have hFiltered : (D.erase p).filter (fun v => ordinaryContacts G J v = 1) = S := by
    ext v
    simp only [S, mem_filter, mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hvD, hvOne⟩
      exact ⟨⟨fun h => by subst v; omega, hvD⟩, hvOne⟩
  rw [card_erase_of_mem hpD, hD7, hFiltered] at hOthers
  have hTotalSplit := sum_erase_add D (ordinaryContacts G J) hpD
  have hS5 : 5 ≤ S.card := by omega
  let Bad := J.filter fun a => (fiber G J (K \ J) a).card ≤ 1
  have hDefEach (a : Fin 67) (ha : a ∈ J) :
      (fiber G J (K \ J) a).card +
        (if (fiber G J (K \ J) a).card ≤ 1 then 1 else 0) ≤ 2 := by
    have h := hFiberCap a ha
    split <;> omega
  have hDef := sum_le_sum (s := J) hDefEach
  have hBadCount : (∑ a ∈ J, if (fiber G J (K \ J) a).card ≤ 1 then 1 else 0) = Bad.card := by
    rw [← sum_filter]
    simp [Bad]
  simp only [sum_add_distrib] at hDef
  rw [sum_fiber_sizes G J (K \ J), hBadCount] at hDef
  simp only [sum_const, smul_eq_mul, hJ8] at hDef
  have hBadOne : Bad.card ≤ 1 := by omega
  have hFiberFor (v : Fin 67) (hvS : v ∈ S) : ∃ a ∈ Bad, v ∈ fiber G J D a := by
    have hvD := (mem_filter.mp hvS).1
    have hvOne : (J.filter (G.Adj v)).card = 1 := (mem_filter.mp hvS).2
    obtain ⟨a, ha⟩ := card_eq_one.mp hvOne
    have hvFiber : v ∈ fiber G J D a := mem_filter.mpr ⟨hvD, ha⟩
    have haJ := (fiber_contact hvFiber).1
    have hvOut : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hvD (hJK hvJ)
    have hSeen (x : Fin 67) (hx : x ∈ fiber G J (K \ J) a) : G.Adj v x :=
      induced_eight_singleton_high_sees_holder hJ hJK hJ8 haJ hvFiber hvOut hx
        (fun T hTK hT hT8 => hMeet T hTK hT hT8 v hvD)
    have hPrivate : (fiber G J (K \ J) a).card ≤ 1 := by
      by_contra! hLarge
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (fiber G J (K \ J) a).card by omega)
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hFib a haJ hx hy hxy) (fiber_contact hvFiber).2 (hSeen x hx) (hSeen y hy)
    exact ⟨a, mem_filter.mpr ⟨haJ, hPrivate⟩, hvFiber⟩
  obtain ⟨v, hvS⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a, haBad, hvFiber⟩ := hFiberFor v hvS
  have haJ := (mem_filter.mp haBad).1
  have hAllFiber (w : Fin 67) (hwS : w ∈ S) : w ∈ fiber G J D a := by
    obtain ⟨b, hbBad, hwFiber⟩ := hFiberFor w hwS
    have hba := card_le_one.mp hBadOne b hbBad a haBad
    simpa [hba] using hwFiber
  have hPrivatePos : 0 < (fiber G J (K \ J) a).card := by
    by_contra! hZero
    have hErase : (∑ x ∈ J.erase a, (fiber G J (K \ J) x).card) ≤ 14 := by
      have h := sum_le_sum (s := J.erase a) (fun x hx => hFiberCap x (mem_of_mem_erase hx))
      simp only [sum_const, smul_eq_mul] at h
      rw [card_erase_of_mem haJ, hJ8] at h
      omega
    have hSplit := sum_erase_add J (fun x => (fiber G J (K \ J) x).card) haJ
    rw [sum_fiber_sizes] at hSplit
    omega
  obtain ⟨holder, hHolder⟩ := card_pos.mp hPrivatePos
  have hSeen (w : Fin 67) (hwS : w ∈ S) : G.Adj w holder := by
    have hwD := (mem_filter.mp hwS).1
    have hwOut : w ∉ J := fun hwJ => (Finset.disjoint_left.mp hDis) hwD (hJK hwJ)
    exact induced_eight_singleton_high_sees_holder hJ hJK hJ8 haJ (hAllFiber w hwS) hwOut hHolder
      (fun T hTK hT hT8 => hMeet T hTK hT hT8 w hwD)
  have hSInd : G.IsIndepSet S := by
    intro x hx y hy hxy hxyEdge
    exact four_clique_absurd hG (fiber_contact (hAllFiber x hx)).2.symm
      (fiber_contact (hAllFiber y hy)).2.symm hxyEdge (fiber_contact hHolder).2
      (hSeen x hx).symm (hSeen y hy).symm
  let U := J.erase a ∪ S
  have hU : G.IsIndepSet U := by
    intro x hx y hy hxy hxyEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hxyEdge
    · have hyD := (mem_filter.mp hy).1
      have hyOut : y ∉ J := fun hyJ => (Finset.disjoint_left.mp hDis) hyD (hJK hyJ)
      exact (fiber_private (hAllFiber y hy) hyOut).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hxyEdge.symm
    · have hxD := (mem_filter.mp hx).1
      have hxOut : x ∉ J := fun hxJ => (Finset.disjoint_left.mp hDis) hxD (hJK hxJ)
      exact (fiber_private (hAllFiber x hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hxyEdge
    · exact hSInd hx hy hxy hxyEdge
  have hUSplit : Disjoint (J.erase a) S := Finset.disjoint_left.mpr (by
    intro x hxJ hxS
    exact (Finset.disjoint_left.mp hDis) (mem_filter.mp hxS).1 (hJK (mem_of_mem_erase hxJ)))
  have hUSize : U.card = 7 + S.card := by
    dsimp [U]
    rw [card_union_of_disjoint hUSplit, card_erase_of_mem haJ, hJ8]
  have hBound := hU.card_le_indepNum
  rw [hAlpha] at hBound
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- An induced eight with at most 89 internal contacts has at least fifteen
private outsiders; a degree sum at most 101 then leaves at most thirteen
contacts to the excluded vertices. -/
theorem induced_eight_private_high_contact_ledger
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hK60 : K.card = 60) (hKComp : K = univ \ D)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hInternal : (∑ x ∈ J, ordinaryContacts G K x) ≤ 89)
    (hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 101) :
    15 ≤ (oneContact G J (K \ J)).card ∧
      (∑ v ∈ D, ordinaryContacts G J v) ≤ 13 := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hInc := induced_incidence_bound hJ hJK hDom
  have hPriv : (oneContact G J (K \ J)).card ≤ 16 := by
    rw [← sum_fiber_sizes]
    have h := sum_le_sum (s := J) (fun a ha => fiber_card_le_two hG (hFib a ha))
    simpa [hJ8] using h
  have hCross : (∑ x ∈ J, ordinaryContacts G D x) = ∑ v ∈ D, ordinaryContacts G J v := by
    calc
      _ = ∑ x ∈ J, (D.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ D, (J.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (J.bipartiteBelow G.Adj v).card = (J.filter (G.Adj v)).card
        congr 1
        ext x
        simp [G.adj_comm v x]
  have hSplit : (∑ x ∈ J, ordinaryContacts G K x) + (∑ x ∈ J, ordinaryContacts G D x) =
      ∑ x ∈ J, G.degree x := by
    rw [hKComp, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  rw [hCross] at hSplit
  rw [hK60, hJ8] at hInc
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- A grade-eight high cannot be bare to a high with six low spokes. -/
theorem grade_eight_center_avoids_six_spoke_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (hG : G.CliqueFree 4) (hH8 : H.card = 8) (hAlpha : G.indepNum = 9)
    (hDegree : ∀ v, G.degree v ≤ 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v, bareDegree G v ≤ 8)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (huH : u ∈ H) (hpH : p ∈ H) (hu8 : bareDegree G u = 8)
    (hup : Bare G u p) (hpSpokes : bareContacts G (univ \ H) p = 6) : False := by
  have hUDegree := independence_nine_grade_eight_degree_le_ten hG hAlpha hu8
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  let L := (univ : Finset (Fin 67)) \ H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hpSpokes
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hpK : p ∉ K := by
    intro hp
    rcases mem_union.mp hp with hpL | hpu'
    · exact (mem_sdiff.mp hpL).2 hpH
    · exact hup.1.ne (mem_singleton.mp hpu').symm
  have hD7 : D.card = 7 := by rw [show D = H.erase u by rfl, card_erase_of_mem huH, hH8]
  have hKComp : K = univ \ D := by
    ext x
    simp [K, L, D] <;> tauto
  have hK60 : K.card = 60 := by rw [hKComp]; simp [card_sdiff, hD7]
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := by
    intro hux
    exact hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _))
    (hCL.trans (subset_union_left))
  have hA7 : A.card = 7 := by simp [A, card_insert_of_notMem huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 10 := by
    have hSub : K.filter (G.Adj u) ⊆ G.neighborFinset u := by
      intro x hx
      exact (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree] at h
    exact h.trans hUDegree
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := by
      have hxA := (mem_erase.mp hx).2
      rcases mem_insert.mp hxA with hxu | hxC
      · exact ((mem_erase.mp hx).1 hxu).elim
      · exact hxC
    have hxp : G.Adj x p := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    have hd := hDegree x
    change (K.filter (G.Adj x)).card ≤ 12
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement hG hK60 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have h := card_sdiff_add_card_inter C J; omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    low_plus_one_high_independence_le_eight hAlpha hLow hFloor hT hTK
  have hDis : Disjoint D K := Finset.disjoint_left.mpr (by
    intro x hxD hxK
    rw [hKComp] at hxK
    exact (mem_sdiff.mp hxK).2 hxD)
  have hAllMeet (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) (hT8 : T.card = 8)
      (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G T v := by
    have hvT : v ∉ T := fun h => (Finset.disjoint_left.mp hDis) hv (hTK h)
    exact grade_eight_induced_eight_meets_omitted_highs hLow hGrade hFloor hT hT8 hTK
      v (mem_sdiff.mpr ⟨mem_of_mem_erase hv, hvT⟩)
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    have hSub : C ∩ J ⊆ (J.erase u).filter (G.Adj p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), (mem_inter.mp hx).2⟩,
        (mem_filter.mp hxC).2.1⟩
    exact hRetain.trans (card_le_card hSub)
  have hMeet (v : Fin 67) (hv : v ∈ H.erase u) (_ : ¬ G.Adj u v) :
      0 < ordinaryContacts G J v := hAllMeet J hJK hJ hJ8 v hv
  have hInternal := eight_high_induced_row_contacts_upper hH8 huH hpH hup.1 hDegree hJ8 huJ hJK hP hMeet
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 79 + G.degree u at hInternal
  have hInternal89 : (∑ x ∈ J, ordinaryContacts G K x) ≤ 89 := by omega
  have hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 101 := by
    have hErase := sum_le_sum (s := J.erase u) (fun x _ => hDegree x)
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => G.degree x) huJ
    omega
  obtain ⟨hQ, hTotal⟩ := induced_eight_private_high_contact_ledger hG hK60 hKComp hJ hJK hJ8 hMax
    hInternal89 hDegreeSum
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hpH⟩
  have hpSix : 6 ≤ ordinaryContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (G.Adj p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hup.1.symm⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2.1⟩
    have huOut : u ∉ C ∩ J := fun h => huC (mem_inter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem huOut] at h
    change _ ≤ ordinaryContacts G J p at h
    omega
  exact induced_eight_singleton_rotation_impossible hG hAlpha hJ hJK hJ8 hDis hD7 hMax hAllMeet
    hQ hTotal hpD hpSix

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- With eight highs at independence nine, six low spokes per high force
all bare grades to be at most seven. -/
theorem eight_highs_bare_degree_le_seven_of_six_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 8)
    (hAlpha : G.indepNum = 9) (hDegree : ∀ x, G.degree x ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) (u : Fin 67) :
    bareDegree G u ≤ 7 := by
  have hGrade := eight_highs_bare_degree_le_eight_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor
  by_contra! hBig
  have hu8 : bareDegree G u = 8 := by have := hGrade u; omega
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  let B := univ.filter (Bare G u)
  have hB8 : B.card = 8 := hu8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun hu => G.irrefl (mem_filter.mp hu).2.1
  have hBContact : bareContacts G B u = 8 := by
    change (B.filter (Bare G u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB8]
  have hBNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hB hLocal (empty_subset _)
      (by simp) (fun x _ => hDegree x)
    simp only [card_empty, add_zero] at hBudget
    rw [hBContact] at hCharge
    omega
  obtain ⟨I, hI, hIOrder, hLost⟩ := exists_ordinary_enlargement hB hBNot
  have hI9 : I.card = 9 := by omega
  have hRetained : 7 ≤ bareContacts G I u := by
    have hSub : B ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    have hp := card_sdiff_add_card_inter B I
    change 7 ≤ (I.filter (Bare G u)).card
    omega
  have huI : u ∉ I := by
    intro huI
    have hPos : 0 < (I.filter (Bare G u)).card := by change 0 < bareContacts G I u; omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    exact hI huI (mem_filter.mp hx).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
  let S := I ∩ H
  let F := S.filter (Bare G u)
  let q := bareContacts G (I \ H) u
  have hPart : (I \ H).card + S.card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have hHighPart : (H \ I).card + S.card = 8 := by
    simpa [S, inter_comm I H, hH] using card_sdiff_add_card_inter H I
  have hRank : 3 ≤ S.card := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := independent_bare_sum_high_low_cap (I := I) hLow (r := 8) (fun x _ => hGrade x)
    have hF := hFloor I hI hI9
    change _ ≤ 5 * (I \ H).card + 8 * S.card at hCap
    omega
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) + F.card ≤ 6 * S.card := by
    have hAt (x : Fin 67) (hx : x ∈ S) :
        bareContacts G (univ \ H) x + (if x ∈ F then 1 else 0) ≤ 6 := by
      have hxH := (mem_inter.mp hx).2
      have hCap := hSpokes x hxH
      by_cases hxF : x ∈ F
      · have hux : Bare G u x := (mem_filter.mp hxF).2
        have hLess : bareContacts G (univ \ H) x ≠ 6 := by
          intro hSix
          exact grade_eight_center_avoids_six_spoke_high hG hH hAlpha hDegree hLow hGrade hFloor
            huH hxH hu8 hux hSix
        simp [hxF]
        omega
      · simp [hxF]
        omega
    have hSum := sum_le_sum (s := S) hAt
    simp only [sum_add_distrib] at hSum
    have hFCount : (∑ x ∈ S, if x ∈ F then 1 else 0) = F.card := by
      rw [← sum_filter]
      have hEq : S.filter (fun x => x ∈ F) = F := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hEq]
      simp
    rw [hFCount] at hSum
    simpa [Nat.mul_comm] using hSum
  have hPartition : q + F.card = bareContacts G I u := by
    have h := bareContacts_partition (I := I) (H := H) (G := G) u
    change q + F.card = bareContacts G I u at h
    exact h
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hCharge := single_le_sum (f := fun v => bareContacts G (I \ H) v)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH, huI⟩)
  have hFloorI := hFloor I hI hI9
  change _ + _ ≤ 5 * (I \ H).card + (∑ x ∈ S, bareContacts G (univ \ H) x) +
    2 * (H \ I).card at hMarked
  change q ≤ _ at hCharge
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.eight_highs_bare_degree_le_seven_of_six_low_spokes
