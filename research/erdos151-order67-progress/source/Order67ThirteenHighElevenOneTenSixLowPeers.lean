import Order67ThirteenHighElevenOneTenSixRows


/-! A (10,6) high cannot have three high bare peers of grade at most nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_ten_six_three_low_grade_peers_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (huH : u ∈ H)
    (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6)
    (hThree : 3 ≤ ((H.filter (Bare G u)).filter (fun x => bareDegree G x ≤ 9)).card) :
    False := by
  let U := isolates G H
  let R := H.filter (Bare G u)
  let T := R.filter (fun x => bareDegree G x ≤ 9)
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hA4 : (A ∩ H).card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hR : A ∩ H = R := by ext x; simp [A,R,bareRow,and_comm]
  have hT : T ⊆ R := filter_subset _ _
  have hR4 : R.card = 4 := hR ▸ hA4
  have hHi : (∑ x ∈ R, bareDegree G x) ≤ 38 := by
    have hLow := sum_le_sum (s := T) (g := fun _ => 9) (fun x hx => (mem_filter.mp hx).2)
    have hRest := sum_le_sum (s := R \ T) (g := fun _ => 11)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
    rw [sum_const,smul_eq_mul] at hLow hRest
    have hSplit := sum_sdiff (f := bareDegree G) hT
    have hCard := card_sdiff_add_card_eq_card hT
    change 3 ≤ T.card at hThree
    omega
  have hNot : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
    have hContact : bareContacts G A u = 10 := by
      have hh : A.filter (Bare G u) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G u)).card = 10
      rw [hh,hA10]
    have hLo := sum_le_sum (s := A \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : A ∩ H ⊆ A)
    rw [sdiff_inter_self_left,hR] at hSum
    have hCards := card_sdiff_add_card_inter A H
    have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huA⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ x ∈ A, bareDegree G x) = effective G A + _ at hRaw
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hA hNot
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨hJ6,hJU1,_,hKeep,hP3,_,_,_,_⟩ :=
    rank_eleven_one_eight_ten_six_successor_profile c hH hAlpha hOne huH hu10 hu6 hJ hChain
  let P := (J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  let V := J ∩ U
  have hTsub : T ⊆ J ∩ H := fun x hx =>
    mem_inter.mpr ⟨hKeep (hT hx),(mem_filter.mp (hT hx)).1⟩
  have hPsub : P ⊆ J ∩ H := filter_subset _ _
  have hVsub : V ⊆ J ∩ H := inter_subset_inter Subset.rfl isolates_subset
  have hTP : Disjoint T P := disjoint_left.mpr fun x hx hp => by
    have h9 := (mem_filter.mp hx).2
    have h10 := (mem_filter.mp hp).2.1
    omega
  have hTV : Disjoint T V := disjoint_left.mpr fun x hx hv =>
    hIso x (mem_inter.mp hv).2 u huH (mem_filter.mp (hT hx)).2.1.symm
  have hPV : Disjoint P V := disjoint_left.mpr fun x hx hv => by
    have h8 := (mem_filter.mp (mem_inter.mp hv).2).2
    have h6 := (mem_filter.mp hx).2.2
    omega
  have hBound := card_le_card (union_subset (union_subset hTsub hPsub) hVsub)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hTV,hPV⟩),
    card_union_of_disjoint hTP,hJ6] at hBound
  change 3 ≤ T.card at hThree
  change P.card = 3 at hP3
  change V.card = 1 at hJU1
  omega

#print axioms rank_eleven_one_eight_ten_six_three_low_grade_peers_impossible
end Erdos151.Order67
