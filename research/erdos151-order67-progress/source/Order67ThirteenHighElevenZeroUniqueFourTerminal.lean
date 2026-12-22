import Order67ThirteenHighElevenZeroTenSixRows
import Order67ThirteenHighElevenIsolatedShortage

/-! Saturated crossings at a (10,6) maximum successor away from the unique grade-eleven hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (p : Fin 67)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10) (hpu : ¬ Bare G u p)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6) :
    let U := isolates G H
    ∃ J : Finset (Fin 67),
      G.IsIndepSet J ∧ u ∉ J ∧ (J ∩ H).card = 6 ∧ (J ∩ U).card = 0 ∧
      ((J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6 )).card = 2 ∧
      (∀ x ∈ (J ∩ H) \ U, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 6)) ∧
      H.filter (Bare G u) ⊆ J ∧
      ∀ x ∈ ((H \ U) \ J).erase u, bareContacts G ((J ∩ H) \ U) x = 2 := by
  intro U
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hA4 : (A ∩ H).card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy
    rw [card_eq_zero.mp hZero] at hx
    exact False.elim (notMem_empty _ hx)
  have hNot : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
    have hContact : bareContacts G A u = 10 := by
      have hh : A.filter (Bare G u) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G u)).card = 10
      rw [hh,hA10]
    have hHi := sum_le_sum (s := A ∩ H) (g := fun _ => 10) (fun x hx => by
      have hxH := (mem_inter.mp hx).2
      have hxne : x ≠ p := by
        intro heq
        subst x
        exact hpu (mem_filter.mp (mem_inter.mp hx).1).2
      exact hUnique x hxH hxne)
    have hLo := sum_le_sum (s := A \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left] at hSum
    have hCards := card_sdiff_add_card_inter A H
    have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ x ∈ A, bareDegree G x) = effective G A + _ at hRaw
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hA hNot
  have hJ11 : J.card = 11 := by rw [hStep.size,hA10]
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨hJ6,hJU1,hr,hKeep,hP,_,hδ,hRaw,hTypes⟩ :=
    rank_eleven_zero_eights_ten_six_successor_profile c hH hAlpha hZero huH hu10 hu6 hJ hChain
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let Z := ((H \ U) \ J).erase u
  have hZX : Z ⊆ (H \ J).erase u := by
    intro x hx
    obtain ⟨hxu,⟨⟨hxH,_⟩,hxJ⟩⟩ := (mem_erase.mp hx).imp_right (fun h =>
      (mem_sdiff.mp h).imp_left mem_sdiff.mp)
    exact mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
  have hZD : Disjoint Z U := Finset.disjoint_left.mpr fun x hx =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp hx).2).1).2
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hMark := rank_eleven_isolated_marked_budget_with_omitted_shortages c hH hIso hJ
    (mem_sdiff.mpr ⟨huH,huJ⟩) hZX hZD
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  rw [hδ,hJ11,hJU1,hZero,hr,if_neg huU] at hMark
  have hU4 : bareContacts G (J ∩ H) u = 4 := by
    have he : (J ∩ H).filter (Bare G u) = H.filter (Bare G u) := by
      ext x
      simp only [mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hKeep (mem_filter.mpr h),h.1⟩,h.2⟩⟩
    change ((J ∩ H).filter (Bare G u)).card = 4
    rw [he]
    have hEq : A ∩ H = H.filter (Bare G u) := by ext x; simp [A,bareRow,and_comm]
    rw [←hEq,hA4]
  have hCenter : bareContacts G J u = 9 := by
    have h := bareContacts_partition (G := G) (I := J) (H := H) u
    omega
  have hSum := bareDegree_sum_eq_effective_add_excess hJ
  change _ = effective G J + _ at hSum
  refine ⟨J,hJ,huJ,hJ6,hJU1,hP,hTypes,hKeep,?_⟩
  intro x hx
  obtain ⟨hxu,⟨⟨hxH,hxU⟩,hxJ⟩⟩ := (mem_erase.mp hx).imp_right (fun h =>
    (mem_sdiff.mp h).imp_left mem_sdiff.mp)
  have hEq : bareContacts G (J ∩ H) x = bareContacts G ((J ∩ H) \ U) x := by
    have h := bareContacts_partition (G := G) (I := J ∩ H) (H := U) x
    have he : ((J ∩ H) ∩ U).filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hIso y (mem_inter.mp (mem_filter.mp hy).1).2 x hxH (mem_filter.mp hy).2.1.symm
    change _ + (((J ∩ H) ∩ U).filter (Bare G x)).card = _ at h
    rw [he,card_empty,add_zero] at h
    exact h.symm
  have hh := single_le_sum (s := Z) (f := fun y => 2 - bareContacts G (J ∩ H) y)
    (fun _ _ => Nat.zero_le _) hx
  have hPair : ({u,x} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G J y - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using Ne.symm hxu),sum_singleton] at hEx
  have hSub := card_le_card (filter_subset_filter (Bare G x) (inter_subset_left : J ∩ H ⊆ J))
  change bareContacts G (J ∩ H) x ≤ bareContacts G J x at hSub
  omega

#print axioms rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
end Erdos151.Order67
