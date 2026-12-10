import Order67ThirteenHighTenNineSixSpoke

/-!
# The actual `(6,9)` successor carries high bare sum at least 44

The weaker successor estimate gives only 41 for general witnesses.  In the
actual successor from a `(6,9)` center, three retained high spokes plus at
least five retained low spokes give the center at least eight bare contacts.
Combining its excess with the local-ten floor forces the five selected highs
to carry bare-degree sum at least 44.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_six_spoke_successor_high_sum_ge_44
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} (hv : v ∈ H) (hb : bareDegree G v = 9)
    (hsp : spokes G H v = 6) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧ v ∉ K ∧
      (K ∩ H).card = 5 ∧
      (∑ a ∈ K ∩ H, bareDegree G a) ≥ 44 ∧
      H.filter (Bare G v) ⊆ K ∧ 5 ≤ bareContacts G (K \ H) v := by
  obtain ⟨K, hK, hK10, hvK, hWidth, hHighKeep, hLowKeep⟩ :=
    thirteen_ten_six_spoke_successor hG hNo14 hAlpha hLow hB hv hb hsp
  have hContacts : 8 ≤ bareContacts G K v := by
    have hHighContacts : 3 ≤ bareContacts G (K ∩ H) v := by
      have hBareCount : bareContacts G H v = 3 := by
        have hsplit := bare_grade_spoke_split (G := G) (H := H) v
        have hbc : bareContacts G H v = 3 := by omega
        exact hbc
      have hSub : H.filter (Bare G v) ⊆ (K ∩ H).filter (Bare G v) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hHighKeep hx, (mem_filter.mp hx).1⟩,
          (mem_filter.mp hx).2⟩
      have hSize : (H.filter (Bare G v)).card = 3 := by
        simpa [bareContacts] using hBareCount
      have hle : (H.filter (Bare G v)).card ≤ ((K ∩ H).filter (Bare G v)).card :=
        card_le_card hSub
      have hthree : 3 ≤ ((K ∩ H).filter (Bare G v)).card := by omega
      simpa [bareContacts] using hthree
    have hLowContacts : 5 ≤ bareContacts G (K \ H) v := hLowKeep
    have hDisj : Disjoint (K ∩ H) (K \ H) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
    have hSplit : (K ∩ H) ∪ (K \ H) = K := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have hFilterDisj : Disjoint ((K ∩ H).filter (Bare G v)) ((K \ H).filter (Bare G v)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact Finset.disjoint_left.mp hDisj (mem_filter.mp hx).1 (mem_filter.mp hx').1
    have hContactUnion : bareContacts G ((K ∩ H) ∪ (K \ H)) v =
        bareContacts G (K ∩ H) v + bareContacts G (K \ H) v := by
      simp only [bareContacts, filter_union]
      exact card_union_of_disjoint hFilterDisj
    rw [hSplit] at hContactUnion
    omega
  have hvOut : v ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hvK⟩
  have hExcess : 6 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have hone := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _)
      hvOut
    have hvTerm : 6 ≤ bareContacts G K v - 2 := by omega
    omega
  have hFloor : 63 ≤ effective G K := by
    have hLocal : OrdinaryLocal G K :=
      ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
    exact effective_floor_at_local_ten hG hNo14 hK hLocal hK10
  have hRawLower : 69 ≤ ∑ a ∈ K, bareDegree G a := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ a ∈ K, bareDegree G a) = effective G K +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
    omega
  have hHighSum : 44 ≤ ∑ a ∈ K ∩ H, bareDegree G a := by
    have hLowSum : (∑ a ∈ K \ H, bareDegree G a) ≤ 25 := by
      have hEach : (∑ a ∈ K \ H, bareDegree G a) ≤
          ∑ a ∈ K \ H, (5 : Nat) :=
        sum_le_sum (fun a ha => hLow a (mem_sdiff.mp ha).2)
      have hLowCard : (K \ H).card = 5 := by
        have h := card_sdiff_add_card_inter K H
        rw [hWidth] at h
        omega
      rw [sum_const, hLowCard] at hEach
      simpa [Nat.mul_comm] using hEach
    have hSumSplit : (∑ a ∈ K, bareDegree G a) =
        (∑ a ∈ K ∩ H, bareDegree G a) + (∑ a ∈ K \ H, bareDegree G a) := by
      have h := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
      rw [sdiff_inter_self_left] at h
      simpa [inter_comm, add_comm] using h.symm
    omega
  exact ⟨K, hK, hK10, hvK, hWidth, hHighSum, hHighKeep, hLowKeep⟩

#print axioms thirteen_ten_six_spoke_successor_high_sum_ge_44

end
end Erdos151.Order67.ElevenHighThirteen
