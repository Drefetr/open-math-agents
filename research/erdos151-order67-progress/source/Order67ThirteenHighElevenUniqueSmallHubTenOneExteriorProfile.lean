import Order67ThirteenHighElevenUniqueSmallHubTenFewExterior
/-! One selected exterior high in a marked ten forces equality everywhere. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical in
theorem rank_eleven_unique_small_hub_leaf_ten_one_exterior_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hOne : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 1) :
    let S := H.filter (Bare G p)
    (J ∩ H).card = 4 ∧ (J ∩ S).card = 3 ∧
      (∀ x ∈ J ∩ S, bareDegree G x = 9) ∧
      (∀ x ∉ J, x ≠ p → x ≠ v → bareContacts G J x ≤ 2) := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let U := J ∩ S
  let V := J ∩ W
  have hV1 : V.card = 1 := hOne
  have hTsplit : T = U ∪ V := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxS : x ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨hxJ,hxS⟩)
      · have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
        have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
        exact mem_union_right _ (mem_inter.mpr ⟨hxJ,hxW⟩)
    · intro hx
      rcases mem_union.mp hx with hxU | hxV
      · exact mem_inter.mpr ⟨(mem_inter.mp hxU).1,(mem_filter.mp (mem_inter.mp hxU).2).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hxV).1,(mem_sdiff.mp (mem_inter.mp hxV).2).1⟩
  have hDis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxV
    exact (mem_sdiff.mp (mem_inter.mp hxV).2).2 (mem_insert_of_mem (mem_inter.mp hxU).2)
  have hTC : T.card = U.card + V.card := by rw [hTsplit,card_union_of_disjoint hDis]
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 9 := by
    intro x hx
    have hxS := (mem_inter.mp hx).2
    have hxH := (mem_filter.mp hxS).1
    have hxp := (mem_filter.mp hxS).2.1.ne.symm
    have hh := hUnique x hxH hxp
    have hn := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 hp2 hUnique hxS
    omega
  have hVC : ∀ x ∈ V, bareDegree G x ≤ 10 := by
    intro x hx
    have hxW := (mem_inter.mp hx).2
    exact hUnique x (mem_sdiff.mp hxW).1 (fun he => (mem_sdiff.mp hxW).2 (he ▸ mem_insert_self _ _))
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 9 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hUC
  have hVSum : (∑ x ∈ V, bareDegree G x) ≤ 10 * V.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := V) hVC
  have hHigh : (∑ x ∈ T, bareDegree G x) = (∑ x ∈ U, bareDegree G x) + (∑ x ∈ V, bareDegree G x) := by
    rw [hTsplit,sum_union hDis]
  have hLo : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ10] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 51 + 4 * T.card := by omega
  have hP : U.card ≤ bareContacts G J p := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hV : 5 ≤ bareContacts G J v := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hpv : p ≠ v := hvp.1.ne
  have hPair : ({p,v} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpv),sum_singleton] at hEx
  have hLocal := rank_eleven_unique_small_hub_leaf_ten_local
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 4 at hWidth
  have hT4 : T.card = 4 := by omega
  have hU3 : U.card = 3 := by omega
  have hL6 : (J \ H).card = 6 := by omega
  have hRawEq : (∑ x ∈ J, bareDegree G x) = 67 := by omega
  have hUSumEq : (∑ x ∈ U, bareDegree G x) = 27 := by omega
  have hUGrade : ∀ x ∈ U, bareDegree G x = 9 := by
    have he : (∑ x ∈ U, bareDegree G x) = ∑ _x ∈ U, (9 : ℕ) := by
      rw [sum_const,smul_eq_mul,hU3]
      omega
    exact (sum_eq_sum_iff_of_le hUC).mp he
  have hExTotal : (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 4 := by omega
  have hNoOther : ∀ x ∉ J, x ≠ p → x ≠ v → bareContacts G J x ≤ 2 := by
    intro x hxJ hxp hxv
    have hTriple : ({p,v,x} : Finset (Fin 67)) ⊆ univ \ J := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_univ _,hpJ⟩
      · exact mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
      · exact mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G J y - 2)
      hTriple (fun _ _ _ => Nat.zero_le _)
    have hpx : p ≠ x := Ne.symm hxp
    have hvx : v ≠ x := Ne.symm hxv
    rw [sum_insert (by simp [hpv,hpx]),sum_insert (by simp [hvx]),sum_singleton] at hh
    omega
  exact ⟨hT4,hU3,hUGrade,hNoOther⟩
#print axioms rank_eleven_unique_small_hub_leaf_ten_one_exterior_profile
end Erdos151.Order67
