import Order67ThirteenHighTwelveElevenFourUniqueExternalDCount

/-! A unique (11,4) hub has no external (10,6) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_no_external_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw6 : spokes G H w = 6) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  obtain ⟨ I, hI, hLocal, hI11, hI6, huI, hKeep, hRet, hTotal, hTypes ⟩ :=
    rank_twelve_eleven_four_unique_hub_external_d_successor c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hw hw10 hw6
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwu := ne_of_mem_erase hw
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hHub := rank_twelve_eleven_four_external_d_successor_hub_contacts c hH hAlpha hSpokes
    hwH hwu hI hLocal hI11 (by omega) huI hRet hTotal
  let A := I ∩ S
  let E := (I ∩ H) \ B
  have hA2 : A.card ≤ 2 := by
    have hs : A ⊆ I.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨ (mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp (mem_inter.mp hx).2).1).2 ⟩
    have hc := card_le_card hs
    change A.card ≤ bareContacts G I u at hc
    omega
  have huB : u ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hS7 : S.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 6 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS7, hH] at hc
    omega
  have hW5 : W.card = 5 := by
    change ((H \ B).erase u).card = 5
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨ huH, huB ⟩), hOutside]
  have hW4 : (W.erase w).card = 4 := by rw [card_erase_of_mem hw, hW5]
  have hEsub : E ⊆ W.erase w := by
    intro x hx
    have hxIH := (mem_sdiff.mp hx).1
    have hxI := (mem_inter.mp hxIH).1
    have hxH := (mem_inter.mp hxIH).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxw : x ≠ w := fun he => hwI (he ▸ hxI)
    exact mem_erase.mpr ⟨ hxw, mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, (mem_sdiff.mp hx).2 ⟩ ⟩ ⟩
  have hCards := card_sdiff_add_card_inter (I ∩ H) B
  have hEqInter : (I ∩ H) ∩ B = A := by ext x; simp [A, S, and_assoc, and_left_comm, and_comm]
  rw [hEqInter, hI6] at hCards
  change E.card + A.card = 6 at hCards
  have hEEq : E = W.erase w := eq_of_subset_of_card_le hEsub (by omega)
  have hAll : W.erase w ⊆ I := by
    intro x hx
    have hxE : x ∈ E := hEEq.symm ▸ hx
    exact (mem_inter.mp (mem_sdiff.mp hxE).1).1
  have hTwo := rank_twelve_eleven_four_external_d_successor_two_d c hH hAlpha hSpokes
    hwH hI hLocal hI11 hI6 hRet hTotal hTypes
  obtain ⟨ a, b, hab, hPair ⟩ := card_eq_two.mp hTwo
  have ha : a ∈ (I ∩ H).filter (fun x => spokes G H x = 6) := hPair.symm ▸ (by simp)
  have hb : b ∈ (I ∩ H).filter (fun x => spokes G H x = 6) := hPair.symm ▸ (by simp)
  have hDprofile : ∀ x ∈ (I ∩ H).filter (fun x => spokes G H x = 6),
      x ∈ W ∧ bareDegree G x = 10 ∧ spokes G H x = 6 := by
    intro x hx
    have hxIH := (mem_filter.mp hx).1
    have hxI := (mem_inter.mp hxIH).1
    have hxH := (mem_inter.mp hxIH).2
    have hx6 := (mem_filter.mp hx).2
    have hx10 : bareDegree G x = 10 := by
      rcases hTypes x hxIH with hp | hp <;> omega
    have hxB : x ∉ B := by
      intro hxB
      exact rank_twelve_eleven_four_unique_hub_no_old_ten_six c hH hAlpha hSpokes
        huH hu11 hu4 hUnique hxH (mem_filter.mp hxB).2 hx10 hx6
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    exact ⟨ mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩, hx10, hx6 ⟩
  have haP := hDprofile a ha
  have hbP := hDprofile b hb
  have hOld3 : ∀ y ∈ (I ∩ H).filter (fun x => spokes G H x = 6), 3 ≤ bareContacts G S y := by
    intro y hy
    have hyP := hDprofile y hy
    have hyW := hyP.1
    have hyI := (mem_inter.mp (mem_filter.mp hy).1).1
    have hHigh : bareContacts G H y = 4 := by
      have hc := (bare_row_cut (G := G) (H := H) y).1
      have he := (bare_row_cut (G := G) (H := H) y).2
      omega
    have hSub : H.filter (Bare G y) ⊆ (S.filter (Bare G y)) ∪ {w} := by
      intro z hz
      have hzH := (mem_filter.mp hz).1
      have hyz := (mem_filter.mp hz).2
      by_cases hzB : z ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨ mem_inter.mpr ⟨ hzB, hzH ⟩, hyz ⟩)
      · by_cases hzu : z = u
        · subst z
          have hyB := (mem_sdiff.mp (mem_of_mem_erase hyW)).2
          exact False.elim (hyB (mem_filter.mpr ⟨ mem_univ _, ⟨ hyz.1.symm, fun ⟨ t, hut, hyt ⟩ => hyz.2 ⟨ t, hyt, hut ⟩ ⟩ ⟩))
        · have hzW : z ∈ W := mem_erase.mpr ⟨ hzu, mem_sdiff.mpr ⟨ hzH, hzB ⟩ ⟩
          by_cases hzw : z = w
          · exact mem_union_right _ (by simp [hzw])
          · have hzI := hAll (mem_erase.mpr ⟨ hzw, hzW ⟩)
            exact False.elim (hI hyI hzI hyz.1.ne hyz.1)
    have hc := card_le_card hSub
    have hu := card_union_le (S.filter (Bare G y)) ({w} : Finset (Fin 67))
    simp only [card_singleton] at hu
    change bareContacts G H y ≤ _ at hc
    change _ ≤ bareContacts G S y + 1 at hu
    omega
  have hCross := rank_twelve_eleven_four_unique_hub_external_crossing_excess c hH hAlpha hSpokes
    huH hu11 hu4 hUnique
  change (∑ x ∈ W, (bareContacts G S x - 2)) ≤ 1 at hCross
  have hPairSub : ({a,b} : Finset (Fin 67)) ⊆ W := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haP.1
    · exact hbP.1
  have hPairSum := sum_le_sum_of_subset_of_nonneg (s := ({a,b} : Finset (Fin 67))) (t := W)
    (f := fun x => bareContacts G S x - 2) hPairSub (by intros; omega)
  simp [hab] at hPairSum
  have ha3 := hOld3 a ha
  have hb3 := hOld3 b hb
  omega

#print axioms rank_twelve_eleven_four_unique_hub_no_external_ten_six
end Erdos151.Order67
