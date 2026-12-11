import Order67ThirteenHighElevenZeroUniqueFourColumnProfile
import Order67BarePacking
import Order67ThirteenHighElevenZeroUniqueFourLocalRow
import Order67ThirteenHighElevenZeroUniqueFourCenter

/-! The graph cut identity feeding the unique four-spoke capped-column profile. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

private theorem reverseBareZeroFour {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x := by
  exact ⟨h.1.symm, fun ⟨z, hzx, hzy⟩ => h.2 ⟨z, hzy, hzx⟩⟩

open Classical in
theorem rank_eleven_zero_unique_four_cut_identity
    {G : SimpleGraph (Fin 67)} {H S W : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13)
    (hZero : (isolates G H).card = 0)
    (hSplit : H = insert p S ∪ W) (hpW : p ∉ W)
    (hDisjSW : Disjoint S W) (hSrow : S = H.filter (Bare G p))
    (hS7 : S.card = 7) (hDelta : (∑ s ∈ S, (7 - spokes G H s)) ≤ 3) :
    (∑ s ∈ S, bareDegree G s) =
      56 - (∑ s ∈ S, (7 - spokes G H s)) +
        ∑ w ∈ W, bareContacts G S w := by
  have hpS : p ∉ S := by
    intro h
    have hpBare := (mem_filter.mp (hSrow ▸ h)).2
    exact hpBare.1.ne rfl
  have hpBare (s : Fin 67) (hs : s ∈ S) : Bare G s p :=
    reverseBareZeroFour (mem_filter.mp (hSrow ▸ hs)).2
  have hNoSS (s t : Fin 67) (hs : s ∈ S) (ht : t ∈ S) : ¬ Bare G s t := by
    intro hst
    have hsp := (hpBare s hs).1.symm
    have htp := (hpBare t ht).1.symm
    exact hst.2 ⟨p, hsp, htp⟩
  have hRowContact (s : Fin 67) (hs : s ∈ S) :
      bareContacts G H s = 1 + bareContacts G W s := by
    have hSet : H.filter (Bare G s) = insert p (W.filter (Bare G s)) := by
      ext x
      constructor
      · intro hx
        have hxH := (mem_filter.mp hx).1
        have hxBare := (mem_filter.mp hx).2
        rw [hSplit] at hxH
        rcases mem_union.mp hxH with hxLeft | hxW
        · rcases mem_insert.mp hxLeft with rfl | hxS
          · exact mem_insert_self _ _
          · have hNot := hNoSS s x hs hxS hxBare
            exact False.elim hNot
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hxW, hxBare⟩)
      · intro hx
        rcases mem_insert.mp hx with rfl | hxW
        · exact mem_filter.mpr ⟨by rw [hSplit]; exact mem_union_left _ (mem_insert_self _ _),
            hpBare s hs⟩
        · exact mem_filter.mpr ⟨by rw [hSplit]; exact mem_union_right _ (mem_filter.mp hxW).1,
            (mem_filter.mp hxW).2⟩
    change (H.filter (Bare G s)).card = 1 + (W.filter (Bare G s)).card
    rw [hSet, card_insert_of_notMem]
    · omega
    · intro hpMember
      exact hpW (mem_filter.mp hpMember).1
  have hAt (s : Fin 67) (hs : s ∈ S) :
      bareDegree G s = spokes G H s + (1 + bareContacts G W s) := by
    obtain ⟨hCut, hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) s
    rw [hRow] at hCut
    change bareContacts G H s + spokes G H s = bareDegree G s at hCut
    rw [hRowContact s hs] at hCut
    omega
  have hSpokeSum : (∑ s ∈ S, spokes G H s) +
      (∑ s ∈ S, (7 - spokes G H s)) = 7 * S.card := by
    calc
      _ = ∑ s ∈ S, (spokes G H s + (7 - spokes G H s)) := by rw [sum_add_distrib]
      _ = ∑ _s ∈ S, (7 : ℕ) := by
        apply sum_congr rfl
        intro s hs
        have hc := c.spokesCap s (by
          have hsH : s ∈ H := by rw [hSrow] at hs; exact (mem_filter.mp hs).1
          exact hsH)
        have hcne : spokes G H s ≠ 8 := by
          intro hc8
          have hsH : s ∈ H := by rw [hSrow] at hs; exact (mem_filter.mp hs).1
          have hmem : s ∈ isolates G H := by
            change s ∈ H.filter (fun x => spokes G H x = 8)
            exact mem_filter.mpr ⟨hsH, hc8⟩
          have : (isolates G H).card > 0 := card_pos.mpr ⟨s, hmem⟩
          omega
        omega
      _ = 7 * S.card := by simp [sum_const, smul_eq_mul, Nat.mul_comm]
  have hSdegree : (∑ s ∈ S, bareDegree G s) =
      (∑ s ∈ S, spokes G H s) + S.card +
        ∑ s ∈ S, bareContacts G W s := by
    calc
      _ = ∑ s ∈ S, (spokes G H s + (1 + bareContacts G W s)) := by
        apply sum_congr rfl
        intro s hs
        exact hAt s hs
      _ = _ := by simp [sum_add_distrib, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hSeven : (∑ s ∈ S, spokes G H s) +
      (∑ s ∈ S, (7 - spokes G H s)) = 49 := by
    simpa [hS7] using hSpokeSum
  calc
    (∑ s ∈ S, bareDegree G s) =
        (∑ s ∈ S, spokes G H s) + S.card +
          ∑ s ∈ S, bareContacts G W s := hSdegree
    _ = 56 - (∑ s ∈ S, (7 - spokes G H s)) +
          ∑ w ∈ W, bareContacts G S w := by
      rw [sum_bareContacts_comm S W]
      omega

open Classical in
theorem rank_eleven_zero_unique_four_graph_column_profile
    {G : SimpleGraph (Fin 67)} {H S W : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hSplit : H = insert p S ∪ W) (hpW : p ∉ W) (hDisjSW : Disjoint S W)
    (hSrow : S = H.filter (Bare G p)) (hS7 : S.card = 7)
    (hDelta : (∑ s ∈ S, (7 - spokes G H s)) ≤ 3)
    (hNoD : ∀ s ∈ S, bareDegree G s = 10 → spokes G H s ≠ 6)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hDemand : 7 + (∑ s ∈ S, (7 - spokes G H s)) ≤
      ∑ w ∈ W, min (bareContacts G S w) 2) :
    (∀ w ∈ W, bareContacts G S w ≤ 3) ∧
      (W.filter (fun w => 3 ≤ bareContacts G S w)).card ≤ 1 ∧
      (∑ w ∈ W, bareContacts G S w) ≤
        8 + (∑ s ∈ S, (7 - spokes G H s)) := by
  have hBsum : (∑ s ∈ S, bareDegree G s) ≤ 64 := by
    have hpS : p ∉ S := by
      intro hp
      exact (mem_filter.mp (hSrow ▸ hp)).2.1.ne rfl
    let T := S.filter (fun s => bareDegree G s = 10)
    have hT : T.card ≤ 1 := rank_eleven_zero_unique_four_at_most_one_ten
      c hH hAlpha (fun x hx => by rw [hSrow] at hx; exact (mem_filter.mp hx).1)
      hDelta hNoD
    have hTsum : (∑ s ∈ T, bareDegree G s) = 10 * T.card := by
      calc
        _ = ∑ _s ∈ T, (10 : ℕ) := by
          apply sum_congr rfl
          intro s hs
          exact (mem_filter.mp hs).2
        _ = _ := by simp [sum_const, smul_eq_mul, Nat.mul_comm]
    have hRest : (∑ s ∈ S \ T, bareDegree G s) ≤ 9 * (S \ T).card := by
      calc
        _ ≤ ∑ _s ∈ S \ T, (9 : ℕ) := sum_le_sum fun s hs => by
          have hsS := (mem_sdiff.mp hs).1
          have hsH : s ∈ H := by rw [hSrow] at hsS; exact (mem_filter.mp hsS).1
          have hsp : s ≠ p := by
            intro hEq
            subst s
            exact hpS hsS
          have hle := hUnique s hsH hsp
          have hne : bareDegree G s ≠ 10 := by
            intro heq
            exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨hsS,heq⟩)
          omega
        _ = _ := by simp [sum_const, smul_eq_mul, Nat.mul_comm]
    have hSplitSum : (∑ s ∈ T, bareDegree G s) +
        (∑ s ∈ S \ T, bareDegree G s) = ∑ s ∈ S, bareDegree G s := by
      simpa [Nat.add_comm] using
        (sum_sdiff (f := bareDegree G) (filter_subset (fun s => bareDegree G s = 10) S))
    have hCardSplit : T.card + (S \ T).card = 7 := by
      have hDis : Disjoint T (S \ T) := disjoint_left.mpr (by
        intro s hs hst
        exact (mem_sdiff.mp hst).2 hs)
      have hUnion : T ∪ (S \ T) = S := by ext s; simp [T]; tauto
      calc
        _ = (T ∪ (S \ T)).card := (card_union_of_disjoint hDis).symm
        _ = S.card := congrArg Finset.card hUnion
        _ = 7 := hS7
    have hTbound : 10 * T.card ≤ 10 := by omega
    omega
  have hCut := rank_eleven_zero_unique_four_cut_identity c hH hZero hSplit hpW hDisjSW hSrow hS7 hDelta
  exact rank_eleven_zero_unique_four_column_profile S W (bareDegree G)
    (bareContacts G S) (∑ s ∈ S, (7 - spokes G H s)) hBsum hDelta hDemand hCut

#print axioms rank_eleven_zero_unique_four_cut_identity
#print axioms rank_eleven_zero_unique_four_graph_column_profile
end Erdos151.Order67
