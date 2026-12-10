import Order67ThirteenHighElevenFiveIsolateTerminalExactWidth

/-! Raw equality in the four-isolate terminal profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical

/-- If the exact isolate terminal selects four eight-spoke hubs, its two
other selected highs have total bare degree twenty. -/
theorem rank_eleven_five_eights_isolate_terminal_four_hub_raw_sum
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) u)
    (hWidth : (I ∩ H).card ≤ 6)
    (hFour : (I ∩ (H.filter fun y => spokes G H y = 8)).card = 4) :
    (∑ x ∈ (I ∩ H) \ (H.filter fun y => spokes G H y = 8), bareDegree G x) = 20 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let L := I \ H
  let T := S ∩ U
  let X := S \ U
  have hExact := rank_eleven_five_eights_isolate_terminal_exact_width c hH hAlpha hMany
    huH hu8 hI hI11 hRet hWidth
  have hW : S.card = 6 := by simpa [S] using hExact.1
  have hTset : T = I ∩ U := by
    ext x
    simp [T, S, U]
  have hTcard : T.card = 4 := by simpa [hTset] using hFour
  have hCards := card_sdiff_add_card_inter I H
  rw [hI11, hW] at hCards
  have hLcard : L.card = 5 := by dsimp [L]; omega
  have hLow : (∑ x ∈ L, bareDegree G x) ≤ 25 := by
    have hEach : ∀ x ∈ L, bareDegree G x ≤ 5 := fun x hx => c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLcard] at h
    simpa [mul_comm] using h
  have hTgrade : (∑ x ∈ T, bareDegree G x) = 32 := by
    have hEach : ∀ x ∈ T, bareDegree G x = 8 := by
      intro x hx
      have hxH := (mem_inter.mp (mem_inter.mp hx).1).2
      have hxU := (mem_inter.mp hx).2
      exact rank_eleven_five_eights_grade_eight c hH hAlpha hMany hxH (mem_filter.mp hxU).2
    calc
      _ = ∑ x ∈ T, (8 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact hEach x hx
      _ = 32 := by simp [hTcard]
  have hXcard : X.card = 2 := by
    have h := card_sdiff_add_card_inter S U
    have hPart : X.card + T.card = S.card := by simpa [X, T, S] using h
    omega
  have hXgrade : (∑ x ∈ X, bareDegree G x) ≤ 20 := by
    have hEach : ∀ x ∈ X, bareDegree G x ≤ 10 := by
      intro x hx
      have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
      have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
      have hb11 : bareDegree G x ≠ 11 :=
        rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
      omega
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hXcard] at h
    simpa [mul_comm] using h
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have huI : u ∉ I := TwelveHighUpper.omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) u)
  have hEx : 3 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hSub : bareContacts G (I \ H) u ≤ bareContacts G I u :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hContact : 3 ≤ bareContacts G I u - 2 := by omega
    exact hContact.trans h
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I +
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) at hRaw
  have hRawLower : 77 ≤ ∑ x ∈ I, bareDegree G x := by rw [hRaw]; omega
  have hRawSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show S ⊆ I from by intro x hx; exact (mem_inter.mp hx).1)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hRawSplit
  have hHighSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show T ⊆ S from inter_subset_left)
  have hSdiff : S \ T = X := by
    ext x
    simp [S, T, X, U]
    tauto
  rw [hSdiff] at hHighSplit
  have hTotal : (∑ x ∈ L, bareDegree G x) +
      (∑ x ∈ X, bareDegree G x) + 32 = ∑ x ∈ I, bareDegree G x := by
    calc
      _ = (∑ x ∈ L, bareDegree G x) +
          ((∑ x ∈ X, bareDegree G x) + (∑ x ∈ T, bareDegree G x)) := by
            rw [hTgrade]
            omega
      _ = (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := by rw [hHighSplit]
      _ = ∑ x ∈ I, bareDegree G x := hRawSplit
  have hXlower : 20 ≤ ∑ x ∈ X, bareDegree G x := by omega
  exact Nat.le_antisymm hXgrade hXlower

#print axioms rank_eleven_five_eights_isolate_terminal_four_hub_raw_sum

end Erdos151.Order67
