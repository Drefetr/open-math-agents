import Order67ThirteenHighElevenTwoTenSixRows
import Order67ThirteenHighElevenIsolatedShortage

/-! Saturated crossings at a (10,6) maximum successor once grade eleven is excluded. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_ten_six_saturated_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6) :
    let U := isolates G H
    let R := H.filter (Bare G u)
    ∃ J : Finset (Fin 67), J ∩ H = R ∪ U ∧ u ∉ J ∧
      (∀ x ∈ R, bareDegree G x = 10 ∧ spokes G H x = 6) ∧
      ∀ x ∈ ((H \ U) \ R).erase u, 2 ≤ bareContacts G R x := by
  intro U R
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hA4 : (A ∩ H).card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hR : A ∩ H = R := by ext x; simp [A,R,bareRow,and_comm]
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hNot : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
    have hContact : bareContacts G A u = 10 := by
      have hh : A.filter (Bare G u) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G u)).card = 10
      rw [hh,hA10]
    have hHi := sum_le_sum (s := A ∩ H) (g := fun _ => 10) (fun x hx => hGrade x (mem_inter.mp hx).2)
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
  obtain ⟨hJ6,hJU2,hr,hRows⟩ := rank_eleven_two_eights_ten_six_successor_rows c hH hAlpha hTwo huH hu10 hu6 hJ hChain
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hRU : Disjoint R U := Finset.disjoint_left.mpr fun x hx hxU =>
    hIso x hxU u huH (mem_filter.mp hx).2.1.symm
  have hUJ : U ⊆ J := by
    have hEq : J ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by rw [hTwo,hJU2])
    exact hEq ▸ inter_subset_left
  have hSH : J ∩ H = R ∪ U := by
    symm
    apply eq_of_subset_of_card_le
    · apply union_subset
      · exact fun x hx => mem_inter.mpr ⟨(hRows x hx).1,(mem_filter.mp hx).1⟩
      · exact fun x hx => mem_inter.mpr ⟨hUJ hx,isolates_subset hx⟩
    · rw [card_union_of_disjoint hRU,←hR,hA4,show U.card = 2 from hTwo,hJ6]
  let Z := ((H \ U) \ R).erase u
  have hZX : Z ⊆ (H \ J).erase u := by
    intro x hx
    obtain ⟨hxu,⟨⟨hxH,hxU⟩,hxR⟩⟩ := (mem_erase.mp hx).imp_right (fun h =>
      (mem_sdiff.mp h).imp_left mem_sdiff.mp)
    refine mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxJ
    have hh : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
    rw [hSH,mem_union] at hh
    exact hh.elim hxR hxU
  have hZD : Disjoint Z U := Finset.disjoint_left.mpr fun x hx =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp hx).2).1).2
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hδ : sevenDeficit G H J = 4 := by
    unfold sevenDeficit
    rw [hSH,sum_union hRU]
    have hδR : (∑ v ∈ R, (7 - spokes G H v)) = 4 := by
      calc
        _ = ∑ _v ∈ R, (1 : ℕ) := sum_congr rfl fun x hx => by rw [(hRows x hx).2.2]
        _ = 4 := by rw [sum_const,smul_eq_mul,mul_one,←hR,hA4]
    have hδU : (∑ v ∈ U, (7 - spokes G H v)) = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [(mem_filter.mp hx).2]
      decide
    omega
  have hMark := rank_eleven_isolated_marked_budget_with_omitted_shortages c hH hIso hJ
    (mem_sdiff.mpr ⟨huH,huJ⟩) hZX hZD
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  rw [hδ,hJ11,hJU2,hTwo,hr,if_neg huU] at hMark
  refine ⟨J,hSH,huJ,fun x hx => (hRows x hx).2,?_⟩
  intro x hx
  have hxH := (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp hx).2).1).1
  have hUEmpty : U.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    hIso y (mem_filter.mp hy).1 x hxH (mem_filter.mp hy).2.1.symm
  have hEq : bareContacts G (J ∩ H) x = bareContacts G R x := by
    rw [hSH]
    change ((R ∪ U).filter (Bare G x)).card = (R.filter (Bare G x)).card
    rw [filter_union,hUEmpty,union_empty]
  have hh := single_le_sum (s := Z) (f := fun y => 2 - bareContacts G (J ∩ H) y)
    (fun _ _ => Nat.zero_le _) hx
  rw [hEq] at hh
  omega

#print axioms rank_eleven_two_eights_ten_six_saturated_successor
end Erdos151.Order67
