import Order67ThirteenHighTenSevenGradeEightSlots
import Order67ThirteenHighTenSevenGradeEightPrivate
import Order67ThirteenHighTenSevenGradeEightPure

/-!
# Thirteen highs at independence ten: a `(7,8)` high's bare mate has degree at least eleven

Combining the ordinary-private lower bound `33 - d_G(u) ≤ |Priv(A)|` with the
eight-slot capacity count, the bare high mate `u` of a `(7,8)` seven-spoke high
must have ordinary degree at least eleven.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (oneContact sum_fiber_sizes fiber ordinaryContacts)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hb : bareDegree G v = 8) (huv : Bare G v u) :
    11 ≤ G.degree u := by
  classical
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hb
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  -- split the private count into low and high fibers
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  have hFPart (a : Fin 67) : (fiber G A (univ \ A) a).card = L a + U a := by
    have hEq : fiber G A (univ \ A) a = fiber G A (lows H \ A) a ∪ fiber G A (H \ A) a := by
      ext x
      simp only [fiber, lows, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
      tauto
    have hDisj : Disjoint (fiber G A (lows H \ A) a) (fiber G A (H \ A) a) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
        ((mem_sdiff.mp (mem_filter.mp hy).1).1)
    rw [hEq, card_union_of_disjoint hDisj]
  have hPrivEq : (oneContact G A (univ \ A)).card = ∑ a ∈ A, (L a + U a) := by
    rw [← sum_fiber_sizes G A (univ \ A)]
    exact sum_congr rfl (fun a _ => hFPart a)
  have hLowSum : (∑ a ∈ A, U a) = (oneContact G A (H \ A)).card :=
    sum_fiber_sizes G A (H \ A)
  -- high private outsiders number at most eleven
  have hvNotOne : v ∉ oneContact G A (H \ A) := by
    intro h
    have hAll : A.filter (G.Adj v) = A :=
      filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2.1)
    have hpy : (A.filter (G.Adj v)).card = 1 := by
      simpa [ordinaryContacts] using (mem_filter.mp h).2
    rw [hAll] at hpy
    have hcard1 : A.card = 1 := hpy
    omega
  have hHighLe : (oneContact G A (H \ A)).card ≤ 11 := by
    have hvHA : v ∈ H \ A := mem_sdiff.mpr ⟨hv, hvA⟩
    have hsub : oneContact G A (H \ A) ⊆ (H \ A).erase v := by
      intro x hx
      have hxHA : x ∈ H \ A := (mem_filter.mp hx).1
      exact mem_erase.mpr ⟨fun h => hvNotOne (h ▸ hx), hxHA⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hvHA] at h1
    have hHcard : (H \ A).card ≤ 12 := by
      have hsub2 : H \ A ⊆ H.erase u := by
        intro x hx
        obtain ⟨hxH, hxA⟩ := mem_sdiff.mp hx
        exact mem_erase.mpr ⟨fun h => hxA (h ▸ (mem_filter.mpr ⟨mem_univ u, huv⟩)), hxH⟩
      have := card_le_card hsub2
      rw [card_erase_of_mem hu, hH] at this
      exact this
    omega
  -- slot capacities
  have hSlots := thirteen_ten_seven_spoke_grade_eight_high_slots hG hNo14 hAlpha hLow hB
    hv hu hc hb huv
  have hSlots' : (∀ a ∈ A, L a ≤ 2) ∧
      (∀ a ∈ A, L a = 2 → U a = 0) ∧
      (∀ a ∈ A, L a = 1 → U a ≤ 2) ∧
      (∀ a ∈ A, L a = 0 → U a ≤ 5) := hSlots
  obtain ⟨hL2, hU0, hU1, hU5⟩ := hSlots'
  -- the ordinary-private lower bound
  have hLower := thirteen_ten_seven_spoke_grade_eight_private_lower hG hNo14 hAlpha hLow hB
    hv hu hc hb huv
  -- suppose the degree were at most ten
  by_contra hdeg
  push Not at hdeg
  have hPrivateGe : 23 ≤ ∑ a ∈ A, (L a + U a) := by
    have h := hLower
    rw [show (oneContact G (univ.filter (Bare G v))
        (univ \ univ.filter (Bare G v))).card = (oneContact G A (univ \ A)).card from rfl,
      hPrivEq] at h
    omega
  have hLowGe : 12 ≤ ∑ a ∈ A, L a := by
    have hsum : (∑ a ∈ A, (L a + U a)) = (∑ a ∈ A, L a) + ∑ a ∈ A, U a :=
      Finset.sum_add_distrib
    have hUle : (∑ a ∈ A, U a) ≤ 11 := by
      rw [hLowSum]; exact hHighLe
    omega
  have hSlot := thirteen_ten_eight_slot_bound A L U hA8 hL2 hU0 hU1 hU5 hLowGe
  omega

#print axioms thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven

open Classical in
/-- Two seven-spoke highs cannot be bare adjacent. -/
theorem thirteen_ten_two_seven_spoke_bare_adjacent_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hv7 : spokes G H v = 7) (hu7 : spokes G H u = 7) (huv : Bare G v u) : False := by
  have hbv := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hB hv hv7
  have hbu := thirteen_ten_seven_spoke_grade_le_eight hG hNo14 hAlpha hLow hB hu hu7
  have hbveq : bareDegree G v = 8 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    have hpos : 1 ≤ bareContacts G H v := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huv⟩⟩
    omega
  have hvuBare : Bare G u v :=
    ⟨huv.1.symm, fun ⟨w, hwu, hwv⟩ => huv.2 ⟨w, hwv, hwu⟩⟩
  have hbueq : bareDegree G u = 8 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) u
    have hpos : 1 ≤ bareContacts G H u := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvuBare⟩⟩
    omega
  have hdeg := thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven hG hNo14 hAlpha hLow hB
    hH hv hu hv7 hbveq huv
  have hpure := thirteen_ten_seven_spoke_grade_eight_pure hG hNo14 hAlpha hLow hB hu hu7 hbueq
  have hle : G.degree u ≤ bareDegree G u := by
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, hpure x (by simpa [G.mem_neighborFinset] using hx)⟩
  omega

#print axioms thirteen_ten_two_seven_spoke_bare_adjacent_impossible

end

end Erdos151.Order67.ElevenHighThirteen
