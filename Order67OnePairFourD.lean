import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Order67GraphTerminalOverlap

/-! Finite high-row constraints for the one-pair four-D geometry. -/

namespace Erdos151.Order67

open Finset

private def onePairFourDEdges : Finset (Fin 14 × Fin 14) :=
  {(0,1),(2,10),(3,11),(4,12),(5,13),(6,7),(6,10),(7,11),
   (8,9),(8,12),(9,13),(10,12),(10,13),(11,12),(11,13)}

abbrev OnePairFourDAdjacent (a b : Fin 14) : Prop :=
  (a,b) ∈ onePairFourDEdges ∨ (b,a) ∈ onePairFourDEdges

def OnePairFourDIndependent (S : Finset (Fin 14)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ OnePairFourDAdjacent a b

private theorem one_pair_four_d_excludes {S : Finset (Fin 14)} {a b : Fin 14}
    (h : OnePairFourDIndependent S) (ha : a ∈ S) (hab : OnePairFourDAdjacent a b) : b ∉ S :=
  fun hb => h a ha b hb hab

/-- Once both high vertices 12 and 13 are chosen, two bare pairs limit
the high support to at most six vertices. -/
theorem one_pair_four_d_two_retained_width_le_six (S : Finset (Fin 14))
    (hInd : OnePairFourDIndependent S) (h12 : 12 ∈ S) (h13 : 13 ∈ S) :
    S.card ≤ 6 := by
  have h4 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 4)
  have h5 := one_pair_four_d_excludes hInd h13 (by decide : OnePairFourDAdjacent 13 5)
  have h8 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 8)
  have h9 := one_pair_four_d_excludes hInd h13 (by decide : OnePairFourDAdjacent 13 9)
  have h10 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 10)
  have h11 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 11)
  by_cases h0 : (0 : Fin 14) ∈ S
  · have h1 := one_pair_four_d_excludes hInd h0 (by decide : OnePairFourDAdjacent 0 1)
    by_cases h6 : (6 : Fin 14) ∈ S
    · have h7 := one_pair_four_d_excludes hInd h6 (by decide : OnePairFourDAdjacent 6 7)
      have hSub : S ⊆ ({0,2,3,6,12,13} : Finset (Fin 14)) := by
        intro x hx
        fin_cases x <;> simp_all
      exact (card_le_card hSub).trans (by decide)
    · have hSub : S ⊆ ({0,2,3,7,12,13} : Finset (Fin 14)) := by
        intro x hx
        fin_cases x <;> simp_all
      exact (card_le_card hSub).trans (by decide)
  · by_cases h6 : (6 : Fin 14) ∈ S
    · have h7 := one_pair_four_d_excludes hInd h6 (by decide : OnePairFourDAdjacent 6 7)
      have hSub : S ⊆ ({1,2,3,6,12,13} : Finset (Fin 14)) := by
        intro x hx
        fin_cases x <;> simp_all
      exact (card_le_card hSub).trans (by decide)
    · have hSub : S ⊆ ({1,2,3,7,12,13} : Finset (Fin 14)) := by
        intro x hx
        fin_cases x <;> simp_all
      exact (card_le_card hSub).trans (by decide)

/-- A width-six row retaining the four old highs at 10 must also choose
3, which together with 12 and 13 gives three contacts at omitted 11. -/
theorem one_pair_four_d_width_six_forces_three (S : Finset (Fin 14))
    (hInd : OnePairFourDIndependent S) (h6 : 6 ∈ S)
    (h12 : 12 ∈ S) (h13 : 13 ∈ S) (hSize : S.card = 6) : 3 ∈ S := by
  have h4 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 4)
  have h5 := one_pair_four_d_excludes hInd h13 (by decide : OnePairFourDAdjacent 13 5)
  have h7 := one_pair_four_d_excludes hInd h6 (by decide : OnePairFourDAdjacent 6 7)
  have h8 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 8)
  have h9 := one_pair_four_d_excludes hInd h13 (by decide : OnePairFourDAdjacent 13 9)
  have h10 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 10)
  have h11 := one_pair_four_d_excludes hInd h12 (by decide : OnePairFourDAdjacent 12 11)
  by_contra h3
  by_cases h0 : (0 : Fin 14) ∈ S
  · have h1 := one_pair_four_d_excludes hInd h0 (by decide : OnePairFourDAdjacent 0 1)
    have hSub : S ⊆ ({0,2,6,12,13} : Finset (Fin 14)) := by
      intro x hx
      fin_cases x <;> simp_all
    have := card_le_card hSub
    simp at this
    omega
  · have hSub : S ⊆ ({1,2,6,12,13} : Finset (Fin 14)) := by
      intro x hx
      fin_cases x <;> simp_all
    have := card_le_card hSub
    simp at this
    omega

/-- Two selected degree-ten candidates force 12 and 13; the third
candidate 11 is bare-adjacent to both. -/
theorem one_pair_four_d_two_tens_force_twelve_thirteen (S : Finset (Fin 14))
    (hInd : OnePairFourDIndependent S)
    (hTwo : 2 ≤ (S ∩ ({11,12,13} : Finset (Fin 14))).card) :
    12 ∈ S ∧ 13 ∈ S := by
  have h11 : (11 : Fin 14) ∉ S := by
    intro hh
    have h12 := one_pair_four_d_excludes hInd hh (by decide : OnePairFourDAdjacent 11 12)
    have h13 := one_pair_four_d_excludes hInd hh (by decide : OnePairFourDAdjacent 11 13)
    have hSub : S ∩ ({11,12,13} : Finset (Fin 14)) ⊆ {11} := by
      intro x hx
      simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl
      · rfl
      · exact (h12 hx.1).elim
      · exact (h13 hx.1).elim
    have := card_le_card hSub
    simp at this
    omega
  have hSub : S ∩ ({11,12,13} : Finset (Fin 14)) ⊆ {12,13} := by
    intro x hx
    simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl
    · exact (h11 hx.1).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEq : S ∩ ({11,12,13} : Finset (Fin 14)) = {12,13} :=
    eq_of_subset_of_card_le hSub (by simp; omega)
  have hBoth : (12 : Fin 14) ∈ S ∩ ({11,12,13} : Finset (Fin 14)) ∧
      (13 : Fin 14) ∈ S ∩ ({11,12,13} : Finset (Fin 14)) := by rw [hEq]; decide
  exact ⟨(mem_inter.mp hBoth.1).1, (mem_inter.mp hBoth.2).1⟩

/-- Seven high choices cannot contain two degree-ten candidates. -/
theorem one_pair_four_d_width_seven_ten_cap (S : Finset (Fin 14))
    (hInd : OnePairFourDIndependent S) (hWidth : 7 ≤ S.card) :
    (S ∩ ({11,12,13} : Finset (Fin 14))).card ≤ 1 := by
  by_contra h
  have hTwo : 2 ≤ (S ∩ ({11,12,13} : Finset (Fin 14))).card := by omega
  obtain ⟨h12, h13⟩ := one_pair_four_d_two_tens_force_twelve_thirteen S hInd hTwo
  have := one_pair_four_d_two_retained_width_le_six S hInd h12 h13
  omega

/-- The numerical terminal bounds leave only XI of high width six.
The candidate count excludes the source, and the width-eight premise is
the availability bound after retaining the four old highs. -/
theorem one_pair_four_d_terminal_rank_arithmetic
    (m w k : Nat)
    (hMoves : m ≤ 2) (hWidth : w ≤ 4 + 2 * m)
    (hCandidates : k ≤ 3) (hWideCandidates : 7 ≤ w → k ≤ 1)
    (hNoEight : w ≠ 8)
    (hRaw : (if m = 0 then 63 else if m = 1 then 74 else 84) + (8 - m) ≤
      5 * (10 + m - w) + 9 * w + k) :
    m = 1 ∧ w = 6 := by
  have hW : w ≤ 8 := by omega
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with hm | hm | hm
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    omega
  · subst m
    simp at hRaw
    by_cases hw : 7 ≤ w
    · have := hWideCandidates hw
      omega
    · omega

open Classical in
/-- The only surviving XI projection is excluded by the three bare
high contacts at 11. -/
theorem one_pair_four_d_width_six_ambient_false
    {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (H R : Finset (Fin n)) (S : Finset (Fin 14))
    (hEdges : ∀ i j, OnePairFourDAdjacent i j ↔ Bare G (e i) (e j))
    (hLabels : ∀ i, i ∈ S ↔ e i ∈ R ∩ H)
    (hH : ∀ i, e i ∈ H)
    (hInd : G.IsIndepSet R) (hCenterOut : e 10 ∉ R)
    (hFloor : 74 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hRaw : (∑ z ∈ R, bareDegree G z) ≤ 81)
    (hCenter : 9 ≤ bareContacts G R (e 10))
    (h6 : 6 ∈ S) (h12 : 12 ∈ S) (h13 : 13 ∈ S)
    (hSize : S.card = 6) : False := by
  have hSInd : OnePairFourDIndependent S := by
    intro a ha b hb hab
    have hBare := (hEdges a b).mp hab
    exact hInd (mem_inter.mp ((hLabels a).mp ha)).1
      (mem_inter.mp ((hLabels b).mp hb)).1 hBare.1.ne hBare.1
  have h3 := one_pair_four_d_width_six_forces_three S hSInd h6 h12 h13 hSize
  have h11Out : e 11 ∉ R := by
    intro hh
    have hBare := (hEdges 12 11).mp (by decide)
    exact hInd (mem_inter.mp ((hLabels 12).mp h12)).1 hh hBare.1.ne hBare.1
  have hSubset : ({e 3, e 12, e 13} : Finset (Fin n)) ⊆
      (R ∩ H).filter (Bare G (e 11)) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨(hLabels 3).mp h3, (hEdges 11 3).mp (by decide)⟩
    · exact mem_filter.mpr ⟨(hLabels 12).mp h12, (hEdges 11 12).mp (by decide)⟩
    · exact mem_filter.mpr ⟨(hLabels 13).mp h13, (hEdges 11 13).mp (by decide)⟩
  have hThree : 3 ≤ bareContacts G (R ∩ H) (e 11) := by
    have hCard := card_le_card hSubset
    have hA : e 3 ≠ e 12 := fun h => by have := e.injective h; contradiction
    have hB : e 3 ≠ e 13 := fun h => by have := e.injective h; contradiction
    have hC : e 12 ≠ e 13 := fun h => by have := e.injective h; contradiction
    simpa [bareContacts, hA, hB, hC] using hCard
  have hx : e 11 ∈ (H \ R).erase (e 10) :=
    mem_erase.mpr ⟨fun hh => by have := e.injective hh; contradiction,
      mem_sdiff.mpr ⟨hH 11, h11Out⟩⟩
  have hSingle := single_le_sum
    (f := fun z => bareContacts G (R ∩ H) z - 2)
    (fun _ _ => Nat.zero_le _) hx
  have hBound := terminal_floor_add_excess_le_bare_degree_sum
    hInd (hH 10) hCenterOut hFloor
  omega

open Classical in
/-- A projected ordinary terminal is impossible when its grade bounds and
retention are supplied. The hypotheses separate the arithmetic grade cap
from the fixed high-graph calculation. -/
theorem one_pair_four_d_projected_terminal_false
    {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n) (H R : Finset (Fin n)) (S : Finset (Fin 14)) (m : Nat)
    (hEdges : ∀ i j, OnePairFourDAdjacent i j ↔ Bare G (e i) (e j))
    (hLabels : ∀ i, i ∈ S ↔ e i ∈ R ∩ H)
    (hH : ∀ i, e i ∈ H)
    (hInd : G.IsIndepSet R) (hCenterOut : e 10 ∉ R)
    (hMoves : m ≤ 2) (hWidth : S.card ≤ 4 + 2 * m)
    (hKeep : S.card = 4 + 2 * m → 6 ∈ S ∧ 12 ∈ S ∧ 13 ∈ S)
    (hRawBound : (if m = 0 then 63 else if m = 1 then 74 else 84) + (8 - m) ≤
      5 * (10 + m - S.card) + 9 * S.card +
        (S ∩ ({11,12,13} : Finset (Fin 14))).card)
    (hFloor11 : m = 1 → 74 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)
    (hRaw11 : m = 1 → S.card = 6 → (∑ z ∈ R, bareDegree G z) ≤ 81)
    (hCenter : 10 - m ≤ bareContacts G R (e 10)) : False := by
  have hSInd : OnePairFourDIndependent S := by
    intro a ha b hb hab
    have hBare := (hEdges a b).mp hab
    exact hInd (mem_inter.mp ((hLabels a).mp ha)).1
      (mem_inter.mp ((hLabels b).mp hb)).1 hBare.1.ne hBare.1
  have hCandidates : (S ∩ ({11,12,13} : Finset (Fin 14))).card ≤ 3 := by
    have hh := card_le_card (inter_subset_right : S ∩ ({11,12,13} : Finset (Fin 14)) ⊆ _)
    simpa using hh
  have hNoEight : S.card ≠ 8 := by
    intro he
    have hm : m = 2 := by omega
    have hFull : S.card = 4 + 2 * m := by omega
    obtain ⟨_, h12, h13⟩ := hKeep hFull
    have hh := one_pair_four_d_two_retained_width_le_six S hSInd h12 h13
    omega
  have hWide : 7 ≤ S.card → (S ∩ ({11,12,13} : Finset (Fin 14))).card ≤ 1 :=
    one_pair_four_d_width_seven_ten_cap S hSInd
  obtain ⟨hm, hw⟩ := one_pair_four_d_terminal_rank_arithmetic m S.card _
    hMoves hWidth hCandidates hWide hNoEight hRawBound
  have hFull : S.card = 4 + 2 * m := by omega
  obtain ⟨h6, h12, h13⟩ := hKeep hFull
  exact one_pair_four_d_width_six_ambient_false e H R S hEdges hLabels hH hInd hCenterOut
    (hFloor11 hm) (hRaw11 hm hw) (by omega) h6 h12 h13 hw

open Classical in
/-- A selected grade-ten exception contributes at most one above the
grade-nine baseline. -/
theorem one_pair_four_d_high_grade_cap
    {n : Nat} {G : SimpleGraph (Fin n)} (S C : Finset (Fin n))
    (hHigh : ∀ x ∈ S, bareDegree G x ≤ 10)
    (hOther : ∀ x ∈ S, x ∉ C → bareDegree G x ≤ 9) :
    (∑ x ∈ S, bareDegree G x) ≤ 9 * S.card + (S ∩ C).card := by
  have hPoint (x : Fin n) (hx : x ∈ S) :
      bareDegree G x ≤ 9 + if x ∈ C then 1 else 0 := by
    by_cases h : x ∈ C
    · simpa [h] using hHigh x hx
    · simp [h, hOther x hx h]
  have hSum := sum_le_sum hPoint
  have hIndicator : (∑ x ∈ S, (if x ∈ C then 1 else 0)) = (S ∩ C).card := by
    rw [← sum_filter]
    have hEq : S.filter (fun x => x ∈ C) = S ∩ C := by ext x; simp
    rw [hEq]
    simp
  rw [sum_add_distrib] at hSum
  simp only [sum_const, nsmul_eq_mul] at hSum
  rw [hIndicator] at hSum
  simpa [Nat.mul_comm] using hSum

open Classical in
/-- The four-D high geometry contradicts the ambient independent-set
and terminal bounds, starting from the full bare neighborhood of 10. -/
theorem one_pair_four_d_bare_neighborhood_contradiction
    {n : Nat} {G : SimpleGraph (Fin n)} (e : Fin 14 ↪ Fin n)
    (hEdges : ∀ i j, OnePairFourDAdjacent i j ↔ Bare G (e i) (e j))
    (hDegree : bareDegree G (e 10) = 10)
    (hSpokes : bareContacts G (univ \ univ.map e) (e 10) = 6)
    (hHigh : ∀ x ∈ univ.map e, bareDegree G x ≤ 10)
    (hOther : ∀ x ∈ univ.map e, x ≠ e 10 →
      x ∉ ({11,12,13} : Finset (Fin 14)).map e → bareDegree G x ≤ 9)
    (hLow : ∀ x ∉ univ.map e, bareDegree G x ≤ 5)
    (hMax : ∀ R : Finset (Fin n), G.IsIndepSet R → R.card ≤ 12)
    (hFloor : ∀ R : Finset (Fin n), G.IsIndepSet R → OrdinaryLocal G R →
      (R.card = 10 → 63 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2) ∧
      (R.card = 11 → 74 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2) ∧
      (R.card = 12 → 84 ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2)) : False := by
  let H := univ.map e
  let C := ({11,12,13} : Finset (Fin 14)).map e
  let I := univ.filter (Bare G (e 10))
  have hIH : ∀ i, e i ∈ H := fun i => mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hI : I.card = 10 := hDegree
  have hOld : ∀ z ∈ I, Bare G (e 10) z := fun _ hz => (mem_filter.mp hz).2
  have hILow : (I \ H).card = 6 := by
    have hEq : I \ H = (univ \ H).filter (Bare G (e 10)) := by
      ext z
      simp [I, and_comm]
    rw [hEq]
    exact hSpokes
  have hParts := card_inter_add_card_sdiff I H
  have hIHigh : (I ∩ H).card = 4 := by omega
  have hIInd : G.IsIndepSet I := by
    intro a ha b hb _ hab
    exact (hOld a ha).2 ⟨b, (hOld b hb).1.symm, hab.symm⟩
  obtain ⟨R, m, hInd, hLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hIInd
  let S := univ.filter fun j => e j ∈ R
  have hLabels (i : Fin 14) : i ∈ S ↔ e i ∈ R ∩ H := by simp [S, hIH]
  have hMap : S.map e = R ∩ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact (hLabels j).mp hj
    · intro hx
      obtain ⟨hxR, hxH⟩ := mem_inter.mp hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp hxH
      exact mem_map.mpr ⟨j, (hLabels j).mpr (mem_inter.mpr ⟨hxR, hIH j⟩), rfl⟩
  have hWidth : S.card = (R ∩ H).card := by rw [← hMap, card_map]
  have hCandMap : (S ∩ ({11,12,13} : Finset (Fin 14))).map e = (R ∩ H) ∩ C := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      obtain ⟨hjS, hjC⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨(hLabels j).mp hjS, mem_map.mpr ⟨j, hjC, rfl⟩⟩
    · intro hx
      obtain ⟨hxRH, hxC⟩ := mem_inter.mp hx
      obtain ⟨j, hjC, hjEq⟩ := mem_map.mp hxC
      subst x
      exact mem_map.mpr ⟨j, mem_inter.mpr ⟨(hLabels j).mpr hxRH, hjC⟩, rfl⟩
  have hCand : (S ∩ ({11,12,13} : Finset (Fin 14))).card =
      ((R ∩ H) ∩ C).card := by rw [← hCandMap, card_map]
  have hBounds := enlargement_chain_bounds hChain.toEnlargementChain
  have hMove : m ≤ 2 := by have := hMax R hInd; omega
  have hSize : R.card = 10 + m := by omega
  have hHighBound := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hWidthBound : S.card ≤ 4 + 2 * m := by omega
  have hRetain : (I ∩ R).card ≤ bareContacts G R (e 10) := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
  have hRetainParts := card_sdiff_add_card_inter I R
  have hCenter : 10 - m ≤ bareContacts G R (e 10) := by omega
  have hOut : e 10 ∉ R := by
    intro hh
    have hPos : 0 < (R.filter (Bare G (e 10))).card := by
      change 0 < bareContacts G R (e 10)
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    obtain ⟨hzR, hzB⟩ := mem_filter.mp hz
    exact hInd hh hzR hzB.1.ne hzB.1
  have hKeep : S.card = 4 + 2 * m → 6 ∈ S ∧ 12 ∈ S ∧ 13 ∈ S := by
    intro hw
    have hGain : (R ∩ H).card = (I ∩ H).card + 2 * m := by omega
    have hh := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).1
    have hmem (i : Fin 14) (hi : OnePairFourDAdjacent 10 i) : i ∈ S := by
      apply (hLabels i).mpr
      exact mem_inter.mpr ⟨hh (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hEdges 10 i).mp hi⟩, hIH i⟩), hIH i⟩
    exact ⟨hmem 6 (by decide), hmem 12 (by decide), hmem 13 (by decide)⟩
  have hHighSum := one_pair_four_d_high_grade_cap (R ∩ H) C
    (fun x hx => hHigh x (mem_inter.mp hx).2)
    (fun x hx hxC => hOther x (mem_inter.mp hx).2
      (fun he => hOut (he ▸ (mem_inter.mp hx).1)) hxC)
  have hLowSum : (∑ x ∈ R \ H, bareDegree G x) ≤ 5 * (R \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun x hx => hLow x (mem_sdiff.mp hx).2) :
      (∑ x ∈ R \ H, bareDegree G x) ≤ ∑ _x ∈ R \ H, 5)
  have hSplit := sum_sdiff (f := bareDegree G) (show R ∩ H ⊆ R from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hRParts := card_inter_add_card_sdiff R H
  have hRawTotal : (∑ x ∈ R, bareDegree G x) ≤
      5 * (10 + m - S.card) + 9 * S.card +
        (S ∩ ({11,12,13} : Finset (Fin 14))).card := by omega
  let F := if m = 0 then 63 else if m = 1 then 74 else 84
  have hFloorF : F ≤ ∑ z ∈ univ \ R, min (bareContacts G R z) 2 := by
    dsimp [F]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with hm | hm | hm
    · simp [hm]; exact (hFloor R hInd hLocal).1 (by omega)
    · simp [hm]; exact (hFloor R hInd hLocal).2.1 (by omega)
    · simp [hm]; exact (hFloor R hInd hLocal).2.2 (by omega)
  have hExcess := terminal_floor_add_excess_le_bare_degree_sum hInd (hIH 10) hOut hFloorF
  have hRawBound : F + (8 - m) ≤
      5 * (10 + m - S.card) + 9 * S.card +
        (S ∩ ({11,12,13} : Finset (Fin 14))).card := by omega
  have hRaw11 : m = 1 → S.card = 6 → (∑ z ∈ R, bareDegree G z) ≤ 81 := by
    intro hm hw
    have hFull : S.card = 4 + 2 * m := by omega
    obtain ⟨_, h12, _⟩ := hKeep hFull
    have hSInd : OnePairFourDIndependent S := by
      intro a ha b hb hab
      have hBare := (hEdges a b).mp hab
      exact hInd (mem_inter.mp ((hLabels a).mp ha)).1
        (mem_inter.mp ((hLabels b).mp hb)).1 hBare.1.ne hBare.1
    have h11 := one_pair_four_d_excludes hSInd h12 (by decide : OnePairFourDAdjacent 12 11)
    have hSub : S ∩ ({11,12,13} : Finset (Fin 14)) ⊆ {12,13} := by
      intro j hj
      simp only [mem_inter, mem_insert, mem_singleton] at hj ⊢
      rcases hj.2 with rfl | rfl | rfl
      · exact (h11 hj.1).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hCard := card_le_card hSub
    have hTwo : (S ∩ ({11,12,13} : Finset (Fin 14))).card ≤ 2 := by simpa using hCard
    omega
  exact one_pair_four_d_projected_terminal_false e H R S m hEdges hLabels hIH hInd hOut
    hMove hWidthBound hKeep hRawBound
    (fun hm => (hFloor R hInd hLocal).2.1 (by omega)) hRaw11 hCenter

end Erdos151.Order67
