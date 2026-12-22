import Order67PEmptyFiveMixedEZeroRows

/-! One inactive bare edge is incompatible with the zero-exceptional leaf rows. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_five_ezero_inactive_single_impossible
    {G : SimpleGraph (Fin 67)} {H U X F : Finset (Fin 67)} {f : Fin 67 → Fin 67}
    (hU5 : U.card = 5) (hX : X = H \ U)
    (hCover : H = U ∪ U.image f ∪ F) (hFX : F ⊆ X)
    (hFQ : Disjoint F (U.image f))
    (hSpokes : ∀ x ∈ X, spokes G H x ≤ 7)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ X, spokes G H x = 7 → bareDegree G x ≤ 9)
    (hLeaf : ∀ u ∈ U, H.filter (G.Adj u) = {f u})
    (hRows : ∀ u ∈ U, ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      f u ∈ J ∩ X ∧ (J ∩ X).card = 3 ∧ (J ∩ F).card = 2 ∧
      27 ≤ (∑ x ∈ J ∩ X, bareDegree G x) ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1)
    {a b c : Fin 67} (hF : F = {a,b,c}) (hab : Bare G a b)
    (hcZero : ∀ z ∈ F, ¬ Bare G c z) : False := by
  have hcF : c ∈ F := hF.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hXH : X ⊆ H := hX.symm ▸ sdiff_subset
  have hcH := hXH (hFX hcF)
  have hChosen (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJF : (J ∩ F).card = 2) : c ∈ J := by
    by_contra hcJ
    have hJC : J ∩ F ⊆ {a,b} := by
      intro x hx
      obtain ⟨hxJ,hxF⟩ := mem_inter.mp hx
      rw [hF] at hxF
      simp only [mem_insert,mem_singleton] at hxF ⊢
      exact hxF.elim Or.inl (fun h => h.elim Or.inr (fun he => (hcJ (he ▸ hxJ)).elim))
    have hEq : J ∩ F = {a,b} := eq_of_subset_of_card_le hJC (by rw [card_pair hab.1.ne,hJF])
    have haJ := (mem_inter.mp (show a ∈ J ∩ F from hEq.symm ▸ mem_insert_self _ _)).1
    have hbJ := (mem_inter.mp (show b ∈ J ∩ F from hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    exact hJ haJ hbJ hab.1.ne hab.1
  have hcBare : H.filter (Bare G c) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxH,hcx⟩ := mem_filter.mp hx
    rw [hCover] at hxH
    rcases mem_union.mp hxH with hx | hxF
    · rcases mem_union.mp hx with hxU | hxQ
      · have h : c ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hcH,hcx.1.symm⟩
        rw [hLeaf x hxU] at h
        exact disjoint_left.mp hFQ hcF (mem_image.mpr ⟨x,hxU,(mem_singleton.mp h).symm⟩)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hxQ
        obtain ⟨J,hJ,hp,_,hJF,_,_⟩ := hRows u hu
        exact hJ (hChosen J hJ hJF) (mem_inter.mp hp).1 hcx.1.ne hcx.1
    · exact hcZero x hxF hcx
  have hc7 : bareDegree G c ≤ 7 := by
    obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) c
    rw [he'] at he
    have hz : bareContacts G H c = 0 := by simp [bareContacts,hcBare]
    have hh := hSpokes c (hFX hcF)
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨J,hJ,_,hT3,hJF,hRaw,hDef⟩ := hRows u hu
  let T := J ∩ X
  have hcT : c ∈ T := mem_inter.mpr ⟨hChosen J hJ hJF,hFX hcF⟩
  let D := T.erase c
  have hD2 : D.card = 2 := by rw [card_erase_of_mem hcT,show T.card = 3 from hT3]
  have hD10 (x : Fin 67) (hx : x ∈ D) : bareDegree G x = 10 := by
    have hX := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hh := hGrade x (hXH hX)
    have hSplit := sum_erase_add (s := T) (bareDegree G) hcT
    have hSplit' := sum_erase_add (s := D) (bareDegree G) hx
    have hCap := sum_le_sum (s := D.erase x) (g := fun _ => 10)
      (fun y hy => hGrade y (hXH (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hy))).2))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hD2] at hCap
    change 27 ≤ ∑ x ∈ T, bareDegree G x at hRaw
    change (∑ x ∈ D, bareDegree G x) + bareDegree G c = ∑ x ∈ T, bareDegree G x at hSplit
    omega
  have hDefD (x : Fin 67) (hx : x ∈ D) : 1 ≤ 7 - spokes G H x := by
    have hxX := (mem_inter.mp (mem_of_mem_erase hx)).2
    have hn : spokes G H x ≠ 7 := fun he => by
      have := hNoA x hxX he
      have := hD10 x hx
      omega
    have hs := hSpokes x hxX
    omega
  have hSub : D ⊆ J ∩ H := fun x hx =>
    let h := mem_inter.mp (mem_of_mem_erase hx)
    mem_inter.mpr ⟨h.1,hXH h.2⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x) hSub
    (fun _ _ _ => Nat.zero_le _)
  have hLow := sum_le_sum (s := D) (f := fun _ => 1) hDefD
  rw [sum_const,smul_eq_mul,mul_one,hD2] at hLow
  omega

#print axioms noP_five_ezero_inactive_single_impossible
end Erdos151.Order67.ThirteenHighThirteen
