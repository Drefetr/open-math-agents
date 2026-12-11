import Order67ThirteenHighTwelveNoEightTenAAdjacentTensImpossible

/-! Two nonadjacent P highs force eight, nine, or ten distinct A neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_nonadjacent_tens_neighbor_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r) (hNoPR : ¬ Bare G p r)
    (hqOut : q ∈ H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)))
    (hqp : q ≠ p) (hqr : q ≠ r)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    8 + (if Bare G p q then 0 else 1) + (if Bare G r q then 0 else 1) ≤ (aHighsMeetingGradeTen G H).card := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := aHighsMeetingGradeTen G H
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrNotA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hrOut : r ∈ H \ A := mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hAsub : A ⊆ H := filter_subset _ _
  have hA10' : A.card = 10 := hA10
  have hOut3 : (H \ A).card = 3 := by rw [card_sdiff_of_subset hAsub, hH, hA10']
  have hTripleSub : ({p,r,q} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTriple3 : ({p,r,q} : Finset (Fin 67)).card = 3 := by simp [hpr, Ne.symm hqp, Ne.symm hqr]
  have hOut : H \ A = {p,r,q} := (eq_of_subset_of_card_le hTripleSub (by omega)).symm
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hv9 hv7).2
  have hpRow5 : (bareRow G p ∩ H).card = 5 := by have hc := (bare_row_cut (G := G) (H := H) p).1; omega
  have hrRow5 : (bareRow G r ∩ H).card = 5 := by have hc := (bare_row_cut (G := G) (H := H) r).1; omega
  have hpSub : bareRow G p ∩ H ⊆ insert q Np := by
    intro x hx
    have hpx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_filter.mpr ⟨hxA, hpx⟩)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with he | he | he
      . exact False.elim (hpx.1.ne he.symm)
      . subst x; exact False.elim (hNoPR hpx)
      . exact mem_insert.mpr (Or.inl he)
  have hrSub : bareRow G r ∩ H ⊆ insert q Nr := by
    intro x hx
    have hrx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_filter.mpr ⟨hxA, hrx⟩)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with he | he | he
      . subst x; exact False.elim (hNoPR (hSym r p hrx))
      . exact False.elim (hrx.1.ne he.symm)
      . exact mem_insert.mpr (Or.inl he)
  have hp4 : 4 ≤ Np.card := by have hc := card_le_card hpSub; have hi := card_insert_le q Np; omega
  have hr4 : 4 ≤ Nr.card := by have hc := card_le_card hrSub; have hi := card_insert_le q Nr; omega
  have hpExtra : ¬ Bare G p q → 5 ≤ Np.card := by
    intro hn
    have hs : bareRow G p ∩ H ⊆ Np := by
      intro x hx
      rcases mem_insert.mp (hpSub hx) with he | he
      . subst x; exact False.elim (hn (mem_filter.mp (mem_inter.mp hx).1).2)
      . exact he
    have hc := card_le_card hs
    omega
  have hrExtra : ¬ Bare G r q → 5 ≤ Nr.card := by
    intro hn
    have hs : bareRow G r ∩ H ⊆ Nr := by
      intro x hx
      rcases mem_insert.mp (hrSub hx) with he | he
      . subst x; exact False.elim (hn (mem_filter.mp (mem_inter.mp hx).1).2)
      . exact he
    have hc := card_le_card hs
    omega
  have hDisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxR
    have hxA := (mem_filter.mp hxP).1
    have hxType := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes hpH hp10 hrH hr10 hpr
      (mem_filter.mp hxA).1 hxType.1 hxType.2 (hSym p x (mem_filter.mp hxP).2) (hSym r x (mem_filter.mp hxR).2)
  have hSub : Np ∪ Nr ⊆ Q := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    . exact mem_filter.mpr ⟨(mem_filter.mp hx).1, p, hpH, hp10, hSym p x (mem_filter.mp hx).2⟩
    . exact mem_filter.mpr ⟨(mem_filter.mp hx).1, r, hrH, hr10, hSym r x (mem_filter.mp hx).2⟩
  have hc := card_le_card hSub
  rw [card_union_of_disjoint hDisj] at hc
  change 8 + (if Bare G p q then 0 else 1) + (if Bare G r q then 0 else 1) ≤ Q.card
  by_cases hpq : Bare G p q
  . by_cases hrq : Bare G r q
    . simp [hpq, hrq]; omega
    . have he := hrExtra hrq
      simp [hpq, hrq]; omega
  . have he := hpExtra hpq
    by_cases hrq : Bare G r q
    . simp [hpq, hrq]; omega
    . have hf := hrExtra hrq
      simp [hpq, hrq]; omega

#print axioms rank_twelve_no_eight_ten_a_nonadjacent_tens_neighbor_count
end Erdos151.Order67
