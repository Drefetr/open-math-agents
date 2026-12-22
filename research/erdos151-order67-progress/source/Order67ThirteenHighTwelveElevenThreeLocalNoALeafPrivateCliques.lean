import Order67ThirteenHighTwelveElevenThreeLocalNoALeafNoNearNine

/-! Private low fibers and the hub fiber of the dominating leaf row are cliques. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open AtMostFiveHigh (fiber fiber_private swap_two)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_leaf_private_cliques
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7) :
    (∀ a ∈ bareRow G q, G.IsClique (↑(fiber G (bareRow G q) ((univ \ H) \ bareRow G q) a) : Set (Fin 67))) ∧
      G.IsClique (↑(fiber G (bareRow G q) (univ \ bareRow G q) u) : Set (Fin 67)) := by
  let A := bareRow G q
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hq8 : bareDegree G q = 8 := by rcases hTypes.1 q hqS with h | h <;> omega
  have hA : G.IsIndepSet A := bare_row_independent q
  have hA8 : A.card = 8 := (bare_row_card q).trans hq8
  have huq := (mem_filter.mp (mem_inter.mp hqS).1).2
  have hqu : Bare G q u := ⟨huq.1.symm, fun ⟨a, hqa, hua⟩ => huq.2 ⟨a, hua, hqa⟩⟩
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hqu⟩
  have hAH : A ∩ H = {u} := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change (A ∩ H).card + spokes G H q = bareDegree G q at hc
    have hOne : (A ∩ H).card = 1 := by omega
    have he := card_eq_one.mp hOne
    obtain ⟨v, hv⟩ := he
    have huMem : u ∈ A ∩ H := mem_inter.mpr ⟨huA, huH⟩
    rw [hv] at huMem
    have huv : u = v := mem_singleton.mp huMem
    simpa [huv] using hv
  have hCore (a : Fin 67) (ha : a ∈ A) (X : Finset (Fin 67))
      (hOut : X ⊆ univ \ A) (hMode : a = u ∨ X ⊆ univ \ H) :
      G.IsClique (↑(fiber G A X a) : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxX := (mem_filter.mp hx).1
    have hyX := (mem_filter.mp hy).1
    have hxOut : x ∉ A := (mem_sdiff.mp (hOut hxX)).2
    have hyOut : y ∉ A := (mem_sdiff.mp (hOut hyX)).2
    let K := insert x (insert y (A.erase a))
    have hSwap := swap_two hA ha (fiber_private hx hxOut) (fiber_private hy hyOut) hxy hMiss
    have hK9 : K.card = 9 := by change (insert x (insert y (A.erase a))).card = 9; omega
    have hLost : (A \ K).card ≤ 1 := by
      have hs : A \ K ⊆ {a} := by
        intro z hz
        have hzA := (mem_sdiff.mp hz).1
        have hzK := (mem_sdiff.mp hz).2
        apply mem_singleton.mpr
        by_contra hza
        exact hzK (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza, hzA⟩)))
      have hh := card_le_card hs
      simpa using hh
    have hWidth : (K ∩ H).card ≤ 2 := by
      rcases hMode with haU | hLow
      · subst a
        have hErase : (A.erase u) ∩ H = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hzErase := (mem_inter.mp hz).1
          have hzH := (mem_inter.mp hz).2
          have hzMem : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzErase, hzH⟩
          rw [hAH] at hzMem
          exact (ne_of_mem_erase hzErase) (mem_singleton.mp hzMem)
        have hs : K ∩ H ⊆ {x,y} := by
          intro z hz
          have hzK := (mem_inter.mp hz).1
          have hzH := (mem_inter.mp hz).2
          simp only [K, mem_insert] at hzK
          rcases hzK with rfl | rfl | hzErase
          · simp
          · simp
          · have : z ∈ (A.erase u) ∩ H := mem_inter.mpr ⟨hzErase, hzH⟩
            rw [hErase] at this
            exact False.elim (by simpa using this)
        have hh := card_le_card hs
        have hc := card_insert_le x ({y} : Finset (Fin 67))
        simp only [card_singleton] at hc
        omega
      · have hxH : x ∉ H := (mem_sdiff.mp (hLow hxX)).2
        have hyH : y ∉ H := (mem_sdiff.mp (hLow hyX)).2
        have hs : K ∩ H ⊆ A ∩ H := by
          intro z hz
          have hzK := (mem_inter.mp hz).1
          have hzH := (mem_inter.mp hz).2
          simp only [K, mem_insert] at hzK
          rcases hzK with rfl | rfl | hzErase
          · exact False.elim (hxH hzH)
          · exact False.elim (hyH hzH)
          · exact mem_inter.mpr ⟨mem_of_mem_erase hzErase, hzH⟩
        have hh := card_le_card hs
        rw [hAH, card_singleton] at hh
        omega
    exact rank_twelve_eleven_three_unique_hub_no_a_leaf_no_near_nine c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hSwap.1 hK9 hWidth hLost
  constructor
  · intro a ha
    apply hCore a ha ((univ \ H) \ A) (by intro x hx; exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
    right
    exact sdiff_subset
  · exact hCore u huA (univ \ A) (by exact Subset.rfl) (Or.inl rfl)

#print axioms rank_twelve_eleven_three_unique_hub_no_a_leaf_private_cliques
end Erdos151.Order67
