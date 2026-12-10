import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalANeighbor

/-! An independent (10,5) plus three A external quartet is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_quartet_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hq : q ∈ (H \ bareRow G u).erase u) (hq10 : bareDegree G q = 10)
    (hq5 : spokes G H q = 5)
    (hWind : G.IsIndepSet ((H \ bareRow G u).erase u))
    (hA : ∀ x ∈ ((H \ bareRow G u).erase u).erase q, bareDegree G x = 9 ∧ spokes G H x = 7) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let D := W.erase q
  let Q := S.filter (Bare G q)
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hD3 : D.card = 3 := by change (W.erase q).card = 3; rw [card_erase_of_mem hq, hW4]
  have hSpokesOld : ∀ y ∈ W, H.filter (Bare G y) ⊆ S := by
    intro y hy z hz
    have hzH := (mem_filter.mp hz).1
    have hyz := (mem_filter.mp hz).2
    by_cases hzB : z ∈ B
    · exact mem_inter.mpr ⟨ hzB, hzH ⟩
    · have hzu : z ≠ u := by
        intro he
        subst z
        have hyB := (mem_sdiff.mp (mem_of_mem_erase hy)).2
        exact hyB (mem_filter.mpr ⟨ mem_univ _, ⟨ hyz.1.symm, fun ⟨ a, hua, hya ⟩ => hyz.2 ⟨ a, hya, hua ⟩ ⟩ ⟩)
      have hzW : z ∈ W := mem_erase.mpr ⟨ hzu, mem_sdiff.mpr ⟨ hzH, hzB ⟩ ⟩
      exact False.elim (hWind hy hzW hyz.1.ne hyz.1)
  have hOldContacts : ∀ y ∈ W, bareContacts G S y = bareContacts G H y := by
    intro y hy
    change (S.filter (Bare G y)).card = (H.filter (Bare G y)).card
    congr 1
    apply Subset.antisymm
    · exact filter_subset_filter _ inter_subset_right
    · exact fun z hz => mem_filter.mpr ⟨ hSpokesOld y hy hz, (mem_filter.mp hz).2 ⟩
  have hHighContacts : ∀ y ∈ W, bareContacts G H y + spokes G H y = bareDegree G y := by
    intro y hy
    have hc := (bare_row_cut (G := G) (H := H) y).1
    have he := (bare_row_cut (G := G) (H := H) y).2
    omega
  have hQ5 : Q.card = 5 := by
    change bareContacts G S q = 5
    have ho := hOldContacts q hq
    have hh := hHighContacts q hq
    omega
  have hEachD : ∀ y ∈ D, bareContacts G S y = 2 := by
    intro y hy
    have hyW := mem_of_mem_erase hy
    have hprof := hA y hy
    have ho := hOldContacts y hyW
    have hh := hHighContacts y hyW
    omega
  have hSumD : (∑ y ∈ D, bareContacts G S y) = 6 := by
    calc
      _ = ∑ _y ∈ D, (2 : Nat) := sum_congr rfl hEachD
      _ = 6 := by simp [hD3]
  have hEachS : ∀ z ∈ S, bareContacts G D z + (if z ∈ Q then 1 else 0) ≤ 1 := by
    intro z hz
    by_cases hpos : 0 < bareContacts G D z
    · obtain ⟨ y, hy ⟩ := card_pos.mp (show 0 < (D.filter (Bare G z)).card from hpos)
      have hyD := (mem_filter.mp hy).1
      have hzy := (mem_filter.mp hy).2
      have hyz : Bare G y z := ⟨ hzy.1.symm, fun ⟨ a, hya, hza ⟩ => hzy.2 ⟨ a, hza, hya ⟩ ⟩
      have hyW := mem_of_mem_erase hyD
      have hyA := hA y hyD
      have hp := rank_twelve_eleven_three_unique_hub_external_a_old_neighbor_profile c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hyW hyA.1 hyA.2 hz hyz hq hq10 (by omega)
      have hzQ : z ∉ Q := fun hzQ => hp.2.2 (mem_filter.mp hzQ).2
      have hzH := (mem_inter.mp hz).2
      have huz := (mem_filter.mp (mem_inter.mp hz).1).2
      have hzu : Bare G z u := ⟨ huz.1.symm, fun ⟨ a, hza, hua ⟩ => huz.2 ⟨ a, hua, hza ⟩ ⟩
      have hHigh : bareContacts G H z = 2 := by
        have hc := (bare_row_cut (G := G) (H := H) z).1
        have he := (bare_row_cut (G := G) (H := H) z).2
        omega
      have huContact : u ∈ H.filter (Bare G z) := mem_filter.mpr ⟨ huH, hzu ⟩
      have hSub : D.filter (Bare G z) ⊆ (H.filter (Bare G z)).erase u := by
        intro a ha
        have haD := (mem_filter.mp ha).1
        have haW := mem_of_mem_erase haD
        have haH := (mem_sdiff.mp (mem_of_mem_erase haW)).1
        have hau := ne_of_mem_erase haW
        exact mem_erase.mpr ⟨ hau, mem_filter.mpr ⟨ haH, (mem_filter.mp ha).2 ⟩ ⟩
      have hc := card_le_card hSub
      rw [card_erase_of_mem huContact] at hc
      change bareContacts G D z ≤ bareContacts G H z - 1 at hc
      simp only [if_neg hzQ]
      omega
    · have hzZero : bareContacts G D z = 0 := by omega
      by_cases hzQ : z ∈ Q <;> simp [hzQ, hzZero]
  have hSum := sum_le_sum hEachS
  rw [sum_add_distrib, sum_const, smul_eq_mul, hS8] at hSum
  have hInd : (∑ z ∈ S, if z ∈ Q then 1 else 0) = Q.card := by
    have he : S.filter (fun z => z ∈ Q) = Q := by
      ext z
      simp [Q, and_assoc]
    rw [← sum_filter, he]
    simp
  rw [hInd, hQ5] at hSum
  have hSwap := sum_bareContacts_comm (G := G) D S
  omega

#print axioms rank_twelve_eleven_three_unique_hub_external_quartet_impossible
end Erdos151.Order67
