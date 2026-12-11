import Order67ThirteenHighElevenOneElevenStar

/-! Effective cap when the hub and its residual highs are all omitted. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_one_eight_leaf_no_remainder_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hs : s ∈ H.filter (Bare G p)) (hsJ : s ∉ J) (hJ : G.IsIndepSet J)
    (hpJ : p ∉ J)
    (hWJ : Disjoint J ((H \ insert p (isolates G H)) \ H.filter (Bare G p))) :
    effective G J + bareContacts G (J \ H) s ≤
      5 * J.card + 2 * (J ∩ H).card + (J ∩ isolates G H).card +
        2 * (1 + spokes G H p) + 2 := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let W := (H \ insert p U) \ S
  let F := J ∩ H
  let O := (H \ J).erase s
  let A := insert p W
  let Z := O \ A
  have hsH := (mem_filter.mp hs).1
  have hps := (mem_filter.mp hs).2.1
  have hsp : s ≠ p := hps.ne.symm
  obtain ⟨_,_,_,hW,_,_⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hpW : p ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
  have hA : A ⊆ O := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_erase.mpr ⟨Ne.symm hsp,mem_sdiff.mpr ⟨hp,hpJ⟩⟩
    · have hxH := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
      have hxs : x ≠ s := fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hs)
      exact mem_erase.mpr ⟨hxs,mem_sdiff.mpr ⟨hxH,fun h => disjoint_left.mp hWJ h hx⟩⟩
  have hCover (y : Fin 67) (hyH : y ∈ H) (hyp : y ≠ p) (hyW : y ∉ W) : y ∈ U ∨ y ∈ S := by
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · right
      by_contra hn
      exact hyW (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyU⟩,hn⟩)
  have hZ (x : Fin 67) (hx : x ∈ Z) : bareContacts G F x = 0 := by
    obtain ⟨hxO,hxA⟩ := mem_sdiff.mp hx
    have hxH := (mem_sdiff.mp (mem_erase.mp hxO).2).1
    rw [show bareContacts G F x = (F.filter (Bare G x)).card from rfl,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyF,hxy⟩ := mem_filter.mp hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyF
    rcases hCover x hxH (fun h => hxA (mem_insert.mpr (Or.inl h)))
        (fun h => hxA (mem_insert_of_mem h)) with hxU | hxS
    · exact hIso x hxU y hyH hxy.1
    · rcases hCover y hyH (fun h => hpJ (h ▸ hyJ))
          (fun h => disjoint_left.mp hWJ hyJ h) with hyU | hyS
      · exact hIso y hyU x hxH hxy.1.symm
      · exact (bareNeighbors_independent G H p) hxS hyS hxy.1.ne hxy.1
  have hShort := sum_le_sum (s := Z) (f := fun _ => 2)
    (g := fun x => 2 - bareContacts G F x) (fun x hx => by rw [hZ x hx,Nat.sub_zero])
  rw [sum_const,smul_eq_mul] at hShort
  have hShortFull := hShort.trans
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset : Z ⊆ O) (fun _ _ _ => Nat.zero_le _))
  have hOcard : O.card + 1 + F.card = 13 := by
    have hh := card_sdiff_add_card_inter H J
    rw [inter_comm H J,hH] at hh
    have he := card_erase_add_one (mem_sdiff.mpr ⟨hsH,hsJ⟩)
    change O.card + 1 = _ at he
    change _ + F.card = 13 at hh
    omega
  have hZcard : Z.card + (1 + spokes G H p) = O.card := by
    have hh := card_sdiff_add_card_eq_card hA
    have ha : A.card = W.card + 1 := card_insert_of_notMem hpW
    change Z.card + A.card = O.card at hh
    omega
  have hDef (x : Fin 67) (hx : x ∈ F) :
      1 ≤ (8 - spokes G H x) + (if x ∈ U then 1 else 0) := by
    have hxH := (mem_inter.mp hx).2
    have hc := c.spokesCap x hxH
    by_cases h : x ∈ U
    · rw [if_pos h]; omega
    · rw [if_neg h,add_zero]
      by_contra! he
      exact h (mem_filter.mpr ⟨hxH,by omega⟩)
  have hFU : F.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [F,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hDsum := sum_le_sum hDef
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,←sum_filter,hFU,sum_const,smul_eq_mul,mul_one] at hDsum
  have hCap := bare_terminal_remaining_excess_cap hJ hsH hsJ
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    (fun x hx => c.spokesCap x (mem_inter.mp hx).2) (floor := effective G J) le_rfl
  change effective G J + bareContacts G (J \ H) s + (∑ x ∈ F, (8 - spokes G H x)) +
    (∑ x ∈ O, (2 - bareContacts G F x)) + _ ≤ 5 * J.card + F.card + 2 * H.card at hCap
  change Z.card * 2 ≤ (∑ x ∈ O, (2 - bareContacts G F x)) at hShortFull
  change _ ≤ 5 * J.card + 2 * F.card + (J ∩ U).card + _ + 2
  omega

#print axioms rank_eleven_one_eight_leaf_no_remainder_cap
end Erdos151.Order67
