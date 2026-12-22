import Order67PEmptyEightZeroPairK6

/-! Exact budget shape at the single-leaf terminal in the 2,2,2,1,1 profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_k6_d_terminal_exact_shape
    {G : SimpleGraph (Fin 67)} {H J L : Finset (Fin 67)}
    {d a e x E : Fin 67}
    (hUdecomp : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x)
    (hdNotJ : d ∉ J) (haNotJ : a ∉ J)
    (heH : E ∈ H) (heNotU : E ∉ H.filter (fun z => spokes G H z = 8))
    (heNotJ : E ∉ J)
    (heCenterChosen : e ∈ J → bareContacts G (J ∩ H) E ≤ 1)
    (heCenterMissed : e ∉ J → bareContacts G (J ∩ H) E = 0)
    (heLeafMissed : e ∉ J → bareContacts G (J ∩ H) e = 0)
    (haLeaf : bareContacts G (J ∩ H) a = 0)
    (hk6 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) +
        bareRemainingExcess G H J d +
        (∑ y ∈ (H \ J).erase d,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card) :
    bareRemainingExcess G H J d = 0 ∧ e ∈ J ∧ x ∈ J ∧ L ⊆ J := by
  let U := H.filter fun z => spokes G H z = 8
  let S := J ∩ H
  let W := (H \ J).erase d
  let shortage (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hK : (J ∩ U).card = 6 := by simpa [U] using hk6
  have hOmit : (U \ J).card = 2 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hK] at hs
    have hUc : U.card = 8 := by simpa [U] using hUcard
    rw [hUc] at hs
    omega
  have hdU : d ∈ U := by simp [U, hUdecomp]
  have haU : a ∈ U := by simp [U, hUdecomp]
  have heU : e ∈ U := by simp [U, hUdecomp]
  have hxU : x ∈ U := by simp [U, hUdecomp]
  have hEw : E ∈ W := by
    apply mem_erase.mpr
    refine ⟨?_, mem_sdiff.mpr ⟨heH, heNotJ⟩⟩
    intro heq
    subst E
    exact heNotU (by simpa [U] using hdU)
  have haW : a ∈ W := by
    apply mem_erase.mpr
    refine ⟨?_, mem_sdiff.mpr ⟨(mem_filter.mp haU).1, haNotJ⟩⟩
    intro heq
    exact hdNeA heq.symm
  have hCore : (∑ y ∈ S, (7 - spokes G H y)) +
      bareRemainingExcess G H J d + (∑ y ∈ W, shortage y) ≤ 2 := by
    have hh := hSlack
    rw [hk6] at hh
    change (∑ y ∈ S, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ W, shortage y) + 10 ≤ 12 at hh
    omega
  have hESelected : e ∈ J := by
    by_contra heJ
    have heW : e ∈ W := by
      apply mem_erase.mpr
      refine ⟨?_, mem_sdiff.mpr ⟨(mem_filter.mp heU).1, heJ⟩⟩
      intro heq
      exact hdNeE heq.symm
    have hDE : shortage E = 2 := by
      have hz := heCenterMissed heJ
      have hE8 : E ∉ U := by simpa [U] using heNotU
      simp [shortage, S, hE8, hz]
    have heDef : shortage e = 1 := by
      have hz := heLeafMissed heJ
      simp [shortage, S, heU, hz]
    have hPairSub : ({E, e} : Finset (Fin 67)) ⊆ W := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hEw
      · exact heW
    have hSum := sum_le_sum_of_subset_of_nonneg (f := shortage) hPairSub (fun _ _ _ => Nat.zero_le _)
    have hNe : E ≠ e := by
      intro h
      subst e
      exact heNotU (by simpa [U] using heU)
    have hPair : shortage E + shortage e ≤ ∑ y ∈ W, shortage y := by
      simpa [hNe, add_comm, add_left_comm, add_assoc] using hSum
    have hThree : 3 ≤ ∑ y ∈ W, shortage y := by
      rw [hDE, heDef] at hPair
      omega
    omega
  have hDefE : 1 ≤ shortage E := by
    have hle := heCenterChosen hESelected
    have hE8 : E ∉ U := by simpa [U] using heNotU
    simp [shortage, S, hE8]
    omega
  have hDefA : shortage a = 1 := by simp [shortage, S, haU, haLeaf]
  have hPairSub : ({E, a} : Finset (Fin 67)) ⊆ W := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hEw
    · exact haW
  have hSum := sum_le_sum_of_subset_of_nonneg (f := shortage) hPairSub (fun _ _ _ => Nat.zero_le _)
  have hNe : E ≠ a := by
    intro h
    subst a
    exact heNotU (by simpa [U] using haU)
  have hPair : shortage E + shortage a ≤ ∑ y ∈ W, shortage y := by
    simpa [hNe, add_comm, add_left_comm, add_assoc] using hSum
  have hTotal : 2 ≤ ∑ y ∈ W, shortage y := by
    rw [hDefA] at hPair
    omega
  have hRem : bareRemainingExcess G H J d = 0 := by
    omega
  have hPairSubU : ({d, a} : Finset (Fin 67)) ⊆ U \ J := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_sdiff.mpr ⟨hdU, hdNotJ⟩
    · exact mem_sdiff.mpr ⟨haU, haNotJ⟩
  have hPairCard : ({d, a} : Finset (Fin 67)).card = 2 := by simp [hdNeA]
  have hOmitEq : U \ J = {d, a} := by
    symm
    apply eq_of_subset_of_card_le hPairSubU
    rw [hOmit, hPairCard]
  have hMemOfU (y : Fin 67) (hyU : y ∈ U) (hyD : y ≠ d) (hyA : y ≠ a) : y ∈ J := by
    by_contra hyJ
    have hyO : y ∈ U \ J := mem_sdiff.mpr ⟨hyU, hyJ⟩
    rw [hOmitEq] at hyO
    simp only [mem_insert, mem_singleton] at hyO
    rcases hyO with hEq | hEq
    · exact hyD hEq
    · exact hyA hEq
  have heJ : e ∈ J := hMemOfU e heU hdNeE.symm haNeE.symm
  have hxJ : x ∈ J := hMemOfU x hxU hdNeX.symm haNeX.symm
  have hLJ : L ⊆ J := by
    intro y hy
    have hyU : y ∈ U := by
      change y ∈ H.filter _
      rw [hUdecomp]
      exact mem_union.mpr (Or.inr hy)
    exact hMemOfU y hyU (hLavoid y hy).1 (hLavoid y hy).2.1
  exact ⟨hRem, heJ, hxJ, hLJ⟩

#print axioms zero_pair_k6_d_terminal_exact_shape

end Erdos151.Order67.ThirteenHighThirteen
