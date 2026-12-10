import Order67ThirteenHighTwelveElevenThreeTripleWidth

/-! Capped high crossings for linked triples. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
/-- If all high bare edges in a linked-triple configuration have the stated
support, an independent set omitting both hubs has at most ten capped high
crossings. -/
theorem rank_twelve_linked_triples_capped_high_crossings
    {G : SimpleGraph (Fin 67)} {H I T U : Finset (Fin 67)} {u r : Fin 67}
    (hT3 : T.card = 3) (hU3 : U.card = 3)
    (hI : G.IsIndepSet I) (huI : u ∉ I) (hrI : r ∉ I)
    (hCross : ∀ x ∈ T, ∀ y ∈ U, Bare G x y)
    (hTrow : ∀ y ∈ T, ∀ x ∈ H, Bare G y x → x = r ∨ x ∈ U)
    (hUrow : ∀ y ∈ U, ∀ x ∈ H, Bare G y x → x = u ∨ x ∈ T)
    (hRest : ∀ y ∈ H, y ≠ u → y ≠ r → y ∉ T → y ∉ U →
      ∀ x ∈ H, Bare G y x → x = u ∨ x = r) :
    (∑ y ∈ H \ I, min (bareContacts G (I ∩ H) y) 2) ≤ 10 := by
  let S := I ∩ H
  let Y := H \ I
  by_cases hSelectedT : (I ∩ T).Nonempty
  · obtain ⟨w, hw⟩ := hSelectedT
    have hwI := (mem_inter.mp hw).1
    have hwT := (mem_inter.mp hw).2
    have hNoU : ∀ x ∈ U, x ∉ I := by
      intro x hxU hxI
      have hwx := hCross w hwT x hxU
      exact hI hwI hxI hwx.1.ne hwx.1
    let A := insert u (insert r U)
    have hAt (y : Fin 67) (hy : y ∈ Y) :
        min (bareContacts G S y) 2 ≤ if y ∈ A then 2 else 0 := by
      by_cases hyA : y ∈ A
      · simp [hyA]
      · have hyu : y ≠ u := fun he => hyA (by simp [A, he])
        have hyr : y ≠ r := fun he => hyA (by simp [A, he])
        have hyU : y ∉ U := fun hyU => hyA (by simp [A, hyU])
        have hyH := (mem_sdiff.mp hy).1
        have hZero : bareContacts G S y = 0 := by
          unfold bareContacts
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hxS := (mem_filter.mp hx).1
          have hyx := (mem_filter.mp hx).2
          have hxI := (mem_inter.mp hxS).1
          have hxH := (mem_inter.mp hxS).2
          by_cases hyT : y ∈ T
          · rcases hTrow y hyT x hxH hyx with he | hxU
            · exact hrI (he ▸ hxI)
            · exact hNoU x hxU hxI
          · rcases hRest y hyH hyu hyr hyT hyU x hxH hyx with he | he
            · exact huI (he ▸ hxI)
            · exact hrI (he ▸ hxI)
        simp [hyA, hZero]
    have hSum := sum_le_sum hAt
    rw [← sum_filter, sum_const, smul_eq_mul] at hSum
    have hA5 : A.card ≤ 5 := by
      have h1 := card_insert_le r U
      have h2 := card_insert_le u (insert r U)
      change A.card ≤ (insert r U).card + 1 at h2
      omega
    have hFilter : (Y.filter (fun y => y ∈ A)).card ≤ A.card := card_le_card (by
      intro x hx
      exact (mem_filter.mp hx).2)
    change (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ 10
    omega
  · have hNoT : ∀ x ∈ T, x ∉ I := by
      intro x hxT hxI
      exact hSelectedT ⟨x, mem_inter.mpr ⟨hxI, hxT⟩⟩
    let A := insert u (insert r T)
    have hAt (y : Fin 67) (hy : y ∈ Y) :
        min (bareContacts G S y) 2 ≤ if y ∈ A then 2 else 0 := by
      by_cases hyA : y ∈ A
      · simp [hyA]
      · have hyu : y ≠ u := fun he => hyA (by simp [A, he])
        have hyr : y ≠ r := fun he => hyA (by simp [A, he])
        have hyT : y ∉ T := fun hyT => hyA (by simp [A, hyT])
        have hyH := (mem_sdiff.mp hy).1
        have hZero : bareContacts G S y = 0 := by
          unfold bareContacts
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hxS := (mem_filter.mp hx).1
          have hyx := (mem_filter.mp hx).2
          have hxI := (mem_inter.mp hxS).1
          have hxH := (mem_inter.mp hxS).2
          by_cases hyU : y ∈ U
          · rcases hUrow y hyU x hxH hyx with he | hxT
            · exact huI (he ▸ hxI)
            · exact hNoT x hxT hxI
          · rcases hRest y hyH hyu hyr hyT hyU x hxH hyx with he | he
            · exact huI (he ▸ hxI)
            · exact hrI (he ▸ hxI)
        simp [hyA, hZero]
    have hSum := sum_le_sum hAt
    rw [← sum_filter, sum_const, smul_eq_mul] at hSum
    have hA5 : A.card ≤ 5 := by
      have h1 := card_insert_le r T
      have h2 := card_insert_le u (insert r T)
      change A.card ≤ (insert r T).card + 1 at h2
      omega
    have hFilter : (Y.filter (fun y => y ∈ A)).card ≤ A.card := card_le_card (by
      intro x hx
      exact (mem_filter.mp hx).2)
    change (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ 10
    omega

open Classical in
/-- The supported linked-triple configuration contradicts the maximum-twelve
floor. -/
theorem rank_twelve_linked_triples_no_maximum_with_support
    {G : SimpleGraph (Fin 67)} {H I T U : Finset (Fin 67)} {u r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu3 : spokes G H u = 3)
    (hrH : r ∈ H) (hr11 : bareDegree G r = 11) (hr4 : spokes G H r ≤ 4)
    (huNotT : u ∉ T) (huNotU : u ∉ U) (hrNotT : r ∉ T) (hrNotU : r ∉ U) (hur : u ≠ r)
    (hT3 : T.card = 3) (hU3 : U.card = 3) (hTH : T ⊆ H) (hUH : U ⊆ H)
    (hTU : Disjoint T U)
    (hTGrade : ∀ x ∈ T, spokes G H x = 6) (hUGrade : ∀ x ∈ U, spokes G H x = 6)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hCross : ∀ x ∈ T, ∀ y ∈ U, Bare G x y)
    (hTrow : ∀ y ∈ T, ∀ x ∈ H, Bare G y x → x = r ∨ x ∈ U)
    (hUrow : ∀ y ∈ U, ∀ x ∈ H, Bare G y x → x = u ∨ x ∈ T)
    (hRest : ∀ y ∈ H, y ≠ u → y ≠ r → y ∉ T → y ∉ U →
      ∀ x ∈ H, Bare G y x → x = u ∨ x = r) : False := by
  let S := I ∩ H
  let K := T ∪ U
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
  have hWidth := (rank_twelve_eleven_three_linked_triples_maximum_width c hH hAlpha hSpokes
    huH hu3 hrH hr11 hr4 huNotT huNotU hrNotT hrNotU hur hT3 hU3 hTH hUH hTU
    hTGrade hUGrade hI hI12).2
  change S.card ≤ 7 at hWidth
  have hCrossCap := rank_twelve_linked_triples_capped_high_crossings hT3 hU3 hI huI hrI
    hCross hTrow hUrow hRest
  change (∑ y ∈ H \ I, min (bareContacts G S y) 2) ≤ 10 at hCrossCap
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ I \ H, bareDegree G x) +
    (∑ x ∈ S, spokes G H x) + ∑ y ∈ H \ I, min (bareContacts G S y) 2 at hCap
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hHighEq : (∑ x ∈ S, spokes G H x) + (∑ x ∈ S, (7 - spokes G H x)) = 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (7 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  rw [hI12] at hCards
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hZero : (∑ x ∈ S, (7 - spokes G H x)) = 0 := by omega
  have hNoK : Disjoint I K := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxK
    have hxH : x ∈ H := (union_subset hTH hUH) hxK
    have hxS : x ∈ S := mem_inter.mpr ⟨hxI, hxH⟩
    have ht := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hxS
    rcases mem_union.mp hxK with hxT | hxU
    · have hs := hTGrade x hxT
      omega
    · have hs := hUGrade x hxU
      omega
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
    · exact (union_subset hTH hUH) hx
  have hHP : (H \ P).card = 5 := by
    have hc := card_sdiff_add_card_inter H P
    rw [inter_eq_right.mpr hPH, hH, hP8] at hc
    omega
  have hSSub : S ⊆ H \ P := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxr : x ≠ r := fun he => hrI (he ▸ hxI)
    have hxK : x ∉ K := fun hxK => Finset.disjoint_left.mp hNoK hxI hxK
    refine mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxP
    rcases mem_insert.mp hxP with he | hxP
    · exact hxu he
    rcases mem_insert.mp hxP with he | hxK'
    · exact hxr he
    · exact hxK hxK'
  have hSmall := card_le_card hSSub
  rw [hHP] at hSmall
  omega

#print axioms rank_twelve_linked_triples_no_maximum_with_support
#print axioms rank_twelve_linked_triples_capped_high_crossings
end Erdos151.Order67
