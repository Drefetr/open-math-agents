import Order67PEmptyFiveMixedEOneTopology

/-! Two excess highs exhaust the nonroot excess in a one-exceptional leaf terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem noP_five_eone_two_high_excess_forces_low_cap
    {G : SimpleGraph (Fin 67)} {H U J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hHigh7 : (J ∩ H).card = 7) (hU4 : (J ∩ U).card = 4) (hUH : U ⊆ H)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) (hHigh : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hHub9 : ∀ x ∈ U, bareDegree G x ≤ 9)
    {z u d q : Fin 67} (hz : z ∈ J ∩ U) (hz8 : bareDegree G z = 8)
    (hu : u ∈ H \ J) (hd : d ∈ H \ J) (hq : q ∈ H \ J)
    (hud : u ≠ d) (huq : u ≠ q) (hdq : d ≠ q)
    (hu6 : 6 ≤ bareContacts G J u) (hd3 : 3 ≤ bareContacts G J d) (hq3 : 3 ≤ bareContacts G J q) :
    ∀ x ∉ H, x ∉ J → bareContacts G J x ≤ 2 := by
  let V := J ∩ U
  let S := J ∩ H
  let R := S \ V
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl hUH
  have hL5 : (J \ H).card = 5 := by
    have h := card_sdiff_add_card_inter J H
    omega
  have hR3 : R.card = 3 := by
    have h := card_sdiff_add_card_eq_card hVS
    change R.card + V.card = S.card at h
    change V.card = 4 at hU4
    change S.card = 7 at hHigh7
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 25 := by
    have h := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rwa [sum_const,smul_eq_mul,hL5] at h
  have hVSum : (∑ x ∈ V, bareDegree G x) ≤ 35 := by
    have h := sum_le_sum (s := V.erase z) (g := fun _ => 9)
      (fun x hx => hHub9 x (mem_inter.mp (mem_of_mem_erase hx)).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz,show V.card = 4 from hU4] at h
    have he := sum_erase_add (s := V) (bareDegree G) hz
    omega
  have hRSum : (∑ x ∈ R, bareDegree G x) ≤ 30 := by
    have h := sum_le_sum (s := R) (g := fun _ => 10)
      (fun x hx => hHigh x (mem_inter.mp (mem_sdiff.mp hx).1).2)
    rwa [sum_const,smul_eq_mul,hR3] at h
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  have he : J \ (J ∩ H) = J \ H := by ext x; simp
  rw [he] at hSum
  have hSum' := sum_sdiff (f := bareDegree G) hVS
  change (∑ x ∈ R, bareDegree G x) + (∑ x ∈ V, bareDegree G x) = ∑ x ∈ J ∩ H, bareDegree G x at hSum'
  have h90 : (∑ x ∈ J, bareDegree G x) ≤ 90 := by omega
  have h84 : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLoc hJ12
  have hExact := bareDegree_sum_eq_effective_add_excess hJ
  intro x hxH hxJ
  let g := fun y => bareContacts G J y - 2
  let A := ({u,d,q,x} : Finset (Fin 67))
  have hA : A ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hu).2⟩)
      (insert_subset (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hd).2⟩)
      (insert_subset (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hq).2⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩))))
  have hux : u ≠ x := fun he => hxH (he ▸ (mem_sdiff.mp hu).1)
  have hdx : d ≠ x := fun he => hxH (he ▸ (mem_sdiff.mp hd).1)
  have hqx : q ≠ x := fun he => hxH (he ▸ (mem_sdiff.mp hq).1)
  have hs := sum_le_sum_of_subset_of_nonneg (f := g) hA (fun _ _ _ => Nat.zero_le _)
  change (∑ y ∈ ({u,d,q,x} : Finset (Fin 67)), g y) ≤ ∑ y ∈ univ \ J, g y at hs
  rw [sum_insert (by simp [hud,huq,hux]),sum_insert (by simp [hdq,hdx]),sum_pair hqx] at hs
  change (∑ x ∈ J, bareDegree G x) = effective G J + ∑ y ∈ univ \ J, g y at hExact
  dsimp only [g] at hs hExact
  omega

#print axioms noP_five_eone_two_high_excess_forces_low_cap
end Erdos151.Order67.ThirteenHighThirteen
