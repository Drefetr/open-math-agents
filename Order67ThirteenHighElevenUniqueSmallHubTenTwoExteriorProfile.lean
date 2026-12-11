import Order67ThirteenHighElevenUniqueSmallHubTenOneExteriorC2
/-! The two-exterior marked-ten branch has two degree-ten exterior anchors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical in
theorem rank_eleven_unique_small_hub_leaf_ten_two_exterior_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hpJ : p ∉ J)
    (hTwo : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 2) :
    let W := H \ insert p (H.filter (Bare G p))
    (J ∩ H).card = 4 ∧ (∀ x ∈ J ∩ W, bareDegree G x = 10) ∧
      (∀ x ∉ J, x ≠ v → bareContacts G J x ≤ 2) := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let V := J ∩ W
  let U := T \ W
  have hWle : W.card ≤ 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    have hWCard : W.card + S.card + 1 = 13 := by
      dsimp [W]
      rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
      omega
    omega
  have hV2 : V.card = 2 := hTwo
  have hWLost : (W \ J).card ≤ 1 := by
    have hh := card_sdiff_add_card_inter W J
    have heq : (W ∩ J).card = V.card := by simp [V,inter_comm]
    omega
  have hUsub : U ⊆ J ∩ S := by
    intro x hx
    obtain ⟨hxT,hxW⟩ := mem_sdiff.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxT
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    have hxS : x ∈ S := by
      by_contra hn
      exact hxW (mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hn⟩)
    exact mem_inter.mpr ⟨hxJ,hxS⟩
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 8 := by
    intro x hx
    exact rank_eleven_unique_small_hub_one_unselected_exterior_old_grade
      c hH hAlpha hpH hp11 hp2 hUnique hJ hWLost x (hUsub hx)
  have hVC : ∀ x ∈ V, bareDegree G x ≤ 10 := by
    intro x hx
    have hxW := (mem_inter.mp hx).2
    have hxH := (mem_sdiff.mp hxW).1
    have hxp : x ≠ p := fun he => (mem_sdiff.mp hxW).2 (he ▸ mem_insert_self _ _)
    exact hUnique x hxH hxp
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hUC
  have hVSum : (∑ x ∈ V, bareDegree G x) ≤ 10 * V.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := V) hVC
  have hVsub : V ⊆ T := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
  have hTV : T ∩ W = V := by ext x; simp [T,V,W,S,and_assoc,and_left_comm,and_comm]
  have hHigh := sum_sdiff (f := bareDegree G) hVsub
  have hTV' : T \ V = U := by
    ext x
    simp only [U,V,T,mem_sdiff,mem_inter]
    tauto
  rw [hTV'] at hHigh
  have hUCard := card_sdiff_add_card_inter T W
  rw [hTV] at hUCard
  change U.card + V.card = T.card at hUCard
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ10] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 50 + 3 * T.card + 4 := by omega
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hV : 5 ≤ bareContacts G J v := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hLocal := rank_eleven_unique_small_hub_leaf_ten_local
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 4 at hWidth
  have hT4 : T.card = 4 := by omega
  have hU2 : U.card = 2 := by omega
  have hL6 : (J \ H).card = 6 := by omega
  have hVSumEq : (∑ x ∈ V, bareDegree G x) = 20 := by omega
  have hVGrade : ∀ x ∈ V, bareDegree G x = 10 := by
    have he : (∑ x ∈ V, bareDegree G x) = ∑ _x ∈ V, (10 : ℕ) := by
      rw [sum_const,smul_eq_mul,hV2]
      omega
    exact (sum_eq_sum_iff_of_le hVC).mp he
  have hExTotal : (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 3 := by omega
  have hNoOther : ∀ x ∉ J, x ≠ v → bareContacts G J x ≤ 2 := by
    intro x hxJ hxv
    have hPair : ({v,x} : Finset (Fin 67)) ⊆ univ \ J :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩))
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G J y - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    have hvx : v ≠ x := Ne.symm hxv
    rw [sum_insert (by simpa using hvx),sum_singleton] at hh
    omega
  exact ⟨hT4,hVGrade,hNoOther⟩
#print axioms rank_eleven_unique_small_hub_leaf_ten_two_exterior_profile
end Erdos151.Order67
