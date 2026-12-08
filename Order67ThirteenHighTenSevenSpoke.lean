import Order67ThirteenHighTenEightSpokes

/-!
# Thirteen highs at independence ten: seven-spoke, bare-degree-nine highs

A high `v` with `b = 9` and `c = 7` has two high bare spokes and seven low bare
spokes.  Its bare nine-neighbourhood `A` has bare sum at most `55`, and `v`
itself contributes excess seven, so `effective(A) <= 48`.  Since the local
nine-floor is `52`, `A` is not local, and an enlargement step gives a maximum
ten-set retaining at least eight members of `A`.

This module records the effective bound and the resulting successor package.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The bare nine-neighbourhood of a `(b,c) = (9,7)` high has effective sum at
most 48. -/
theorem thirteen_ten_nine_bare_effective_le
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hv : v ∈ H) (hb : bareDegree G v = 9)
    (hsp : spokes G H v = 7) :
    effective G (univ.filter (Bare G v)) ≤ 48 := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G v)
  have hA9 : A.card = 9 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hHI2 : (A ∩ H).card = 2 := by
    have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
    have hbc : bareContacts G H v = 2 := by omega
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext x
      simp [A, and_comm]
    rw [hEq]
    simpa [bareContacts] using hbc
  have hB55 : (∑ a ∈ A, bareDegree G a) ≤ 55 := by
    have hHighSum : (∑ a ∈ A ∩ H, bareDegree G a) ≤ 10 * (A ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := A ∩ H) (fun a _ => thirteen_ten_bare_degree_le_ten hAlpha a)
    have hLowSum : (∑ a ∈ A \ H, bareDegree G a) ≤ 5 * (A \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := A \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
    have hCut := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hcard : (A \ H).card + (A ∩ H).card = 9 := by
      rw [card_sdiff_add_card_inter]
      exact hA9
    omega
  have hExcess : 7 ≤ ∑ z ∈ univ \ A, (bareContacts G A z - 2) := by
    have hmem : v ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _, hvA⟩
    have hsingle := single_le_sum (s := univ \ A)
      (f := fun z => bareContacts G A z - 2) (fun _ _ => Nat.zero_le _) hmem
    have hvContacts : bareContacts G A v = 9 := by
      change (A.filter (Bare G v)).card = 9
      rw [show A.filter (Bare G v) = A from filter_eq_self.mpr
        (fun x hx => (mem_filter.mp hx).2)]
      exact hA9
    omega
  have hEff := bareDegree_sum_eq_effective_add_excess hAind
  change (∑ a ∈ A, bareDegree G a) = effective G A +
    ∑ z ∈ univ \ A, (bareContacts G A z - 2) at hEff
  change effective G A ≤ 48
  omega

#print axioms thirteen_ten_nine_bare_effective_le

open Classical in
/-- The bare nine-neighbourhood of a `(9,7)` high is not local: an enlargement
step gives a maximum ten-set retaining at least eight of its vertices. -/
theorem thirteen_ten_nine_bare_not_local
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hv : v ∈ H) (hb : bareDegree G v = 9)
    (hsp : spokes G H v = 7) :
    ¬ OrdinaryLocal G (univ.filter (Bare G v)) := by
  intro hLocal
  have hA9 : (univ.filter (Bare G v)).card = 9 := by
    simpa [bareDegree] using hb
  have hFloor : 52 ≤ effective G (univ.filter (Bare G v)) :=
    effective_floor_at_local_nine hG hNo14
      (bareNeighbors_independent G univ v) hLocal hA9
  have hEff := thirteen_ten_nine_bare_effective_le hAlpha hLow hv hb hsp
  omega

#print axioms thirteen_ten_nine_bare_not_local

open Classical in
/-- The successor ten-set of a `(9,7)` high retains both high bare spokes and at
least six low bare spokes. -/
theorem thirteen_ten_seven_spoke_successor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hv : v ∈ H) (hb : bareDegree G v = 9)
    (hsp : spokes G H v = 7) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ v ∉ K ∧
      (K ∩ H).card = 4 ∧ H.filter (Bare G v) ⊆ K ∧
      6 ≤ bareContacts G (K \ H) v := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G v)
  have hA9 : A.card = 9 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hNonlocal : ¬ OrdinaryLocal G A :=
    thirteen_ten_nine_bare_not_local hG hNo14 hAlpha hLow hv hb hsp
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hAind hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hA9]
  have hretain8 : 8 ≤ bareContacts G K v := by
    have hself : A.filter (Bare G v) = A := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    have hdiff : (A.filter (Bare G v) \ K).card ≤ 1 := by
      apply (card_le_card ?_).trans hStep.lost
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    have hpart := card_sdiff_add_card_inter (A.filter (Bare G v)) K
    have hcardA : (A.filter (Bare G v)).card = 9 := by rw [hself, hA9]
    rw [hcardA] at hpart
    have hinter : (A.filter (Bare G v) ∩ K).card ≤ (K.filter (Bare G v)).card := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    change 8 ≤ (K.filter (Bare G v)).card
    omega
  change 8 ≤ (K.filter (Bare G v)).card at hretain8
  have hretainB : 8 ≤ bareContacts G K v := by
    change 8 ≤ (K.filter (Bare G v)).card
    exact hretain8
  have hvK : v ∉ K := by
    intro hvK
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (K.filter (Bare G v)).card by omega)
    have hcK : c ∈ K := (mem_filter.mp hc).1
    have hbare : Bare G v c := (mem_filter.mp hc).2
    exact hK hvK hcK hbare.1.ne hbare.1
  have hHigh4 : (K ∩ H).card ≤ 4 := by
    have hsub : K ∩ H ⊆ (A ∩ H) ∪ (K \ A) := by
      intro x hx
      obtain ⟨hxK, hxH⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hxA, hxH⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hxK, hxA⟩)
    have hcard := card_le_card hsub
    have hunion := card_union_le (A ∩ H) (K \ A)
    have hAI2 : (A ∩ H).card = 2 := by
      have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
      have hbc : bareContacts G H v = 2 := by omega
      have hEq : A ∩ H = H.filter (Bare G v) := by
        ext x
        simp [A, and_comm]
      rw [hEq]
      simpa [bareContacts] using hbc
    have hdiff : (K \ A).card ≤ 2 := by
      have hpart1 : (K \ A).card + (K ∩ A).card = K.card :=
        card_sdiff_add_card_inter K A
      have hpart2 : (A \ K).card + (A ∩ K).card = A.card :=
        card_sdiff_add_card_inter A K
      rw [inter_comm A K] at hpart2
      have hsize : K.card = A.card + 1 := hStep.size
      have hlost : (A \ K).card ≤ 1 := hStep.lost
      omega
    omega
  have hHighNotThree : ¬ (K ∩ H).card ≤ 3 := by
    intro h3
    exact thirteen_ten_no_three_high_ten_set hG hNo14 hAlpha hLow hK hK10 hvK h3
      (by omega : 6 ≤ bareContacts G K v)
  have hHighEq : (K ∩ H).card = 4 := by omega
  have hSpokesSub : H.filter (Bare G v) ⊆ K := by
    intro z hz
    by_contra hzK
    have hzA : z ∈ A := by
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    have hzH : z ∈ H := (mem_filter.mp hz).1
    have hsub : K ∩ H ⊆ (A ∩ H).erase z ∪ (K \ A) := by
      intro x hx
      obtain ⟨hxK, hxH⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ A
      · have hxne : x ≠ z := by
          intro hxz
          exact hzK (hxz ▸ hxK)
        exact mem_union_left _ (mem_erase.mpr ⟨hxne, mem_inter.mpr ⟨hxA, hxH⟩⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hxK, hxA⟩)
    have hAI2 : (A ∩ H).card = 2 := by
      have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
      have hbc : bareContacts G H v = 2 := by omega
      have hEq : A ∩ H = H.filter (Bare G v) := by
        ext x
        simp [A, and_comm]
      rw [hEq]
      simpa [bareContacts] using hbc
    have hzMem : z ∈ A ∩ H := mem_inter.mpr ⟨hzA, hzH⟩
    have hdiff : (K \ A).card ≤ 2 := by
      have hpart1 : (K \ A).card + (K ∩ A).card = K.card :=
        card_sdiff_add_card_inter K A
      have hpart2 : (A \ K).card + (A ∩ K).card = A.card :=
        card_sdiff_add_card_inter A K
      rw [inter_comm A K] at hpart2
      have hsize : K.card = A.card + 1 := hStep.size
      have hlost : (A \ K).card ≤ 1 := hStep.lost
      omega
    have hcard := card_le_card hsub
    have hunion := card_union_le ((A ∩ H).erase z) (K \ A)
    have herase : ((A ∩ H).erase z).card = 1 := by
      rw [card_erase_of_mem hzMem, hAI2]
    omega
  have hlow6 : 6 ≤ bareContacts G (K \ H) v := by
    have hpart := bareContacts_partition (I := K) (H := H) (G := G) v
    have hspokeContacts : bareContacts G (K ∩ H) v = 2 := by
      have hEq : (K ∩ H).filter (Bare G v) = H.filter (Bare G v) := by
        apply Finset.Subset.antisymm
        · intro x hx
          exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
        · intro x hx
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hSpokesSub hx, (mem_filter.mp hx).1⟩,
            (mem_filter.mp hx).2⟩
      change ((K ∩ H).filter (Bare G v)).card = 2
      rw [hEq]
      have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
      have hbc : bareContacts G H v = 2 := by omega
      simpa [bareContacts] using hbc
    change bareContacts G (K \ H) v + bareContacts G (K ∩ H) v = bareContacts G K v at hpart
    have htotal : 8 ≤ bareContacts G K v := hretain8
    omega
  exact ⟨K, hK, hK10, hvK, hHighEq, hSpokesSub, hlow6⟩

#print axioms thirteen_ten_seven_spoke_successor

end Erdos151.Order67.ThirteenHighTen
