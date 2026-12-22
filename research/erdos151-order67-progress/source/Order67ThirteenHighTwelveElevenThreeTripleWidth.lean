import Order67ThirteenHighTwelveElevenThreeLinkedTriples

/-! Maximum-set width in the forced linked-triple configuration. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- In the linked-triple configuration, every maximum twelve-set selects at
most seven highs and at most two of the six (10,6) triple vertices. -/
theorem rank_twelve_eleven_three_linked_triples_maximum_width
    {G : SimpleGraph (Fin 67)} {H I T U : Finset (Fin 67)} {u r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu3 : spokes G H u = 3)
    (hrH : r ∈ H) (hr11 : bareDegree G r = 11) (hr4 : spokes G H r ≤ 4)
    (huNotT : u ∉ T) (huNotU : u ∉ U) (hrNotT : r ∉ T) (hrNotU : r ∉ U) (hur : u ≠ r)
    (hT3 : T.card = 3) (hU3 : U.card = 3) (hTH : T ⊆ H) (hUH : U ⊆ H)
    (hTU : Disjoint T U)
    (hTGrade : ∀ x ∈ T, spokes G H x = 6) (hUGrade : ∀ x ∈ U, spokes G H x = 6)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    (I ∩ (T ∪ U)).card ≤ 2 ∧ (I ∩ H).card ≤ 7 := by
  let K := T ∪ U
  let S := I ∩ H
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 2 at hDelta
  have huI : u ∉ I := by
    intro huI
    have ht := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
    omega
  have hrI : r ∉ I := by
    intro hrI
    have ht := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hrI, hrH⟩)
    omega
  have hKH : K ⊆ H := union_subset hTH hUH
  have hEach : ∀ x ∈ I ∩ K, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxK := (mem_inter.mp hx).2
    rcases mem_union.mp hxK with hxT | hxU
    · rw [hTGrade x hxT]
    · rw [hUGrade x hxU]
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hSub : I ∩ K ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, hKH (mem_inter.mp hx).2⟩
  have hSumSub := sum_le_sum_of_subset_of_nonneg (s := I ∩ K) (t := S)
    (f := fun x => 7 - spokes G H x) hSub (fun _ _ _ => Nat.zero_le _)
  have hIK2 : (I ∩ K).card ≤ 2 := by omega
  have hK6 : K.card = 6 := by
    change (T ∪ U).card = 6
    rw [card_union_of_disjoint hTU, hT3, hU3]
  have huK : u ∉ K := fun huK => (mem_union.mp huK).elim huNotT huNotU
  have hrK : r ∉ K := fun hrK => (mem_union.mp hrK).elim hrNotT hrNotU
  let P := insert u (insert r K)
  have hP8 : P.card = 8 := by
    change (insert u (insert r K)).card = 8
    rw [card_insert_of_notMem (by simp [hur, huK]), card_insert_of_notMem hrK, hK6]
  have hPH : P ⊆ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact huH
    rcases mem_insert.mp hx with rfl | hx
    · exact hrH
    · exact hKH hx
  have hHP : (H \ P).card = 5 := by
    have hc := card_sdiff_add_card_inter H P
    rw [inter_eq_right.mpr hPH, hH, hP8] at hc
    omega
  have hSSub : S \ K ⊆ H \ P := by
    intro x hx
    have hxS := (mem_sdiff.mp hx).1
    have hxK := (mem_sdiff.mp hx).2
    have hxI := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxr : x ≠ r := fun he => hrI (he ▸ hxI)
    refine mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxP
    rcases mem_insert.mp hxP with he | hxP
    · exact hxu he
    rcases mem_insert.mp hxP with he | hxK'
    · exact hxr he
    · exact hxK hxK'
  have hRem := card_le_card hSSub
  have hPart := card_sdiff_add_card_inter S K
  have hInterEq : S ∩ K = I ∩ K := by
    ext x
    simp only [S, mem_inter]
    constructor
    · rintro ⟨⟨hxI, _⟩, hxK⟩
      exact ⟨hxI, hxK⟩
    · rintro ⟨hxI, hxK⟩
      exact ⟨⟨hxI, hKH hxK⟩, hxK⟩
  rw [hInterEq] at hPart
  change (I ∩ K).card ≤ 2 ∧ S.card ≤ 7
  omega

#print axioms rank_twelve_eleven_three_linked_triples_maximum_width
end Erdos151.Order67
