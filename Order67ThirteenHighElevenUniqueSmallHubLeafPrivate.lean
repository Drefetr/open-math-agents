import Order67ThirteenHighElevenUniqueThreeSpokeHubLeafNine
import Order67ThirteenHighElevenUniqueSmallHubMarkedNine
import Order67ThirteenHighElevenLowIndependence
import Order67PrivateGroups

/-! The old (8,7) leaf's row has incompatible private-vertex bounds. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two swap_two)

open Classical in
theorem rank_eleven_unique_small_hub_leaf_impossible_of_no_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hpv : Bare G p v)
    (hNoNine : ∀ K : Finset (Fin 67), G.IsIndepSet K → K.card = 9 →
      (K ∩ H).card ≤ 2 → 6 ≤ bareContacts G (K \ H) v → False) : False := by
  let A := bareRow G v
  let B := bareRow G p
  let W := (H \ B).erase p
  let F := (univ \ A).filter fun x => (A.filter (G.Adj x)).card = 1
  let U := fiber G A (univ \ A) p
  let L := (A.erase p).biUnion (fiber G A ((univ \ H) \ A))
  have hA : G.IsIndepSet A := bare_row_independent v
  have hA8 : A.card = 8 := (bare_row_card v).trans hv8
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hvp : Bare G v p :=
    ⟨hpv.1.symm, fun ⟨z, hzv, hzp⟩ => hpv.2 ⟨z, hzp, hzv⟩⟩
  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _, hvp⟩
  have hAH : A ∩ H = {p} := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + spokes G H v = bareDegree G v at hc
    have hOne : (A ∩ H).card = 1 := by omega
    obtain ⟨q, hq⟩ := card_eq_one.mp hOne
    have hpMem : p ∈ A ∩ H := mem_inter.mpr ⟨hpA, hpH⟩
    rw [hq] at hpMem
    simpa only [mem_singleton.mp hpMem] using hq
  have hALow7 : (A \ H).card = 7 := by
    have hc := card_sdiff_add_card_inter A H
    rw [hAH, card_singleton, hA8] at hc
    omega
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    intro x hx
    by_contra! hm
    have hI : G.IsIndepSet (↑(insert x A : Finset _) : Set _) := indep_insert_of_misses hA hm
    have hI9 : (insert x A).card = 9 := by rw [card_insert_of_notMem hx, hA8]
    have hSub : (insert x A ∩ H) ⊆ insert x (A ∩ H) := by
      intro y hy
      obtain ⟨hyI, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyI with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
    have hWidth := (card_le_card hSub).trans (card_insert_le _ _)
    rw [hAH, card_singleton] at hWidth
    have hlost : (bareRow G v \ insert x A).card ≤ 1 := by
      change (A \ insert x A).card ≤ 1
      rw [sdiff_eq_empty_iff_subset.mpr (subset_insert _ _), card_empty]
      decide
    exact hNoNine (insert x A) hI hI9 (by omega)
      (rank_eleven_unique_three_spoke_hub_leaf_nine_retains hv7 hlost)
  have hClique (a : Fin 67) (ha : a ∈ A) (X : Finset (Fin 67))
      (hOut : X ⊆ univ \ A) (hMode : a = p ∨ X ⊆ univ \ H) :
      G.IsClique (↑(fiber G A X a) : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hm
    obtain ⟨hxX, _⟩ := mem_filter.mp hx
    obtain ⟨hyX, _⟩ := mem_filter.mp hy
    have hxOut := (mem_sdiff.mp (hOut hxX)).2
    have hyOut := (mem_sdiff.mp (hOut hyX)).2
    let K := insert x (insert y (A.erase a))
    have hSwap := swap_two hA ha (fiber_private hx hxOut) (fiber_private hy hyOut) hxy hm
    have hK9 : K.card = 9 := by change (insert x (insert y (A.erase a))).card = 9; omega
    have hLost : (A \ K).card ≤ 1 := by
      have hs : A \ K ⊆ {a} := by
        intro z hz
        obtain ⟨hzA, hzK⟩ := mem_sdiff.mp hz
        apply mem_singleton.mpr
        by_contra hza
        exact hzK (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza, hzA⟩)))
      simpa using card_le_card hs
    have hWidth : (K ∩ H).card ≤ 2 := by
      rcases hMode with rfl | hLow
      · have hs : K ∩ H ⊆ {x, y} := by
          intro z hz
          obtain ⟨hzK, hzH⟩ := mem_inter.mp hz
          simp only [K, mem_insert] at hzK
          rcases hzK with rfl | rfl | hzE
          · simp
          · simp
          · have hz : z ∈ A ∩ H := mem_inter.mpr ⟨mem_of_mem_erase hzE, hzH⟩
            rw [hAH] at hz
            exact ((mem_erase.mp hzE).1 (mem_singleton.mp hz)).elim
        exact (card_le_card hs).trans card_le_two
      · have hxH := (mem_sdiff.mp (hLow hxX)).2
        have hyH := (mem_sdiff.mp (hLow hyX)).2
        have hs : K ∩ H ⊆ A ∩ H := by
          intro z hz
          obtain ⟨hzK, hzH⟩ := mem_inter.mp hz
          simp only [K, mem_insert] at hzK
          rcases hzK with rfl | rfl | hzE
          · exact (hxH hzH).elim
          · exact (hyH hzH).elim
          · exact mem_inter.mpr ⟨mem_of_mem_erase hzE, hzH⟩
        have hh := card_le_card hs
        rw [hAH, card_singleton] at hh
        omega
    exact hNoNine K hSwap.1 hK9 hWidth
      (rank_eleven_unique_three_spoke_hub_leaf_nine_retains hv7 hLost)
  have hFUpper : F.card ≤ 20 := by
    have hU2 : U.card ≤ 2 := fiber_card_le_two ctx.fourFree (hClique p hpA (univ \ A) Subset.rfl (Or.inl rfl))
    have hEach (a : Fin 67) (ha : a ∈ A.erase p) :
        (fiber G A ((univ \ H) \ A) a).card ≤ 2 := by
      apply fiber_card_le_two ctx.fourFree
      exact hClique a (mem_of_mem_erase ha) _ (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
        (Or.inr sdiff_subset)
    have hSum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, card_erase_of_mem hpA, hA8] at hSum
    have hL14 : L.card ≤ 14 := by
      have hh : L.card ≤ ∑ a ∈ A.erase p, (fiber G A ((univ \ H) \ A) a).card := card_biUnion_le
      omega
    have hpB : p ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
    have hBhigh : (B ∩ H).card + spokes G H p = 11 := by
      have h := (bare_row_cut (G := G) (H := H) p).1
      change (B ∩ H).card + spokes G H p = bareDegree G p at h
      omega
    have hW4 : W.card ≤ 4 := by
      have h := card_sdiff_add_card_inter H B
      rw [inter_comm H B, hH] at h
      change ((H \ B).erase p).card ≤ 4
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hpH, hpB⟩)]
      omega
    have hCover : F ⊆ U ∪ L ∪ W := by
      intro x hx
      obtain ⟨hxA, hxOne⟩ := mem_filter.mp hx
      obtain ⟨a, ha⟩ := card_eq_one.mp hxOne
      have haA : a ∈ A := (mem_filter.mp (show a ∈ A.filter (G.Adj x) by rw [ha]; simp)).1
      by_cases hap : a = p
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxA, by simpa [hap] using ha⟩))
      · by_cases hxH : x ∈ H
        · have hxB : x ∉ B := by
            intro h
            have hpAdj := (mem_filter.mp h).2.1.symm
            have hpMem : p ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨hpA, hpAdj⟩
            rw [ha] at hpMem
            exact hap (mem_singleton.mp hpMem).symm
          have hxp : x ≠ p := fun h => (mem_sdiff.mp hxA).2 (h ▸ hpA)
          exact mem_union_right _ (mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxB⟩⟩)
        · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨hap, haA⟩, ?_⟩))
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxH⟩, (mem_sdiff.mp hxA).2⟩, ha⟩
    have := card_le_card hCover
    have := card_union_le U L
    have := card_union_le (U ∪ L) W
    omega
  have hOrd := ordinary_private_card_add_degree_sum hA hDom
  change (∑ a ∈ A, G.degree a) + F.card =
    2 * (67 - A.card) + ∑ x ∈ univ \ A, ((A.filter (G.Adj x)).card - 2) at hOrd
  have hvContacts : (A.filter (G.Adj v)).card = 8 := by
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2.1), hA8]
  have hCharge := single_le_sum (s := univ \ A) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)
  have hpDegree : G.degree p = 11 := by
    have he : G.neighborFinset p = B := by
      ext x
      simp only [B, mem_neighborFinset, bareRow, mem_filter, mem_univ, true_and]
      exact ⟨rank_eleven_grade_eleven_pure hAlpha hp11 x, fun h => h.1⟩
    rw [← G.card_neighborFinset_eq_degree, he]
    exact (bare_row_card p).trans hp11
  have hLow := sum_le_sum (s := A \ H) (g := fun _ => 13) (fun x _ => by
    simpa using ctx.no14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree x))
  rw [sum_const, smul_eq_mul, hALow7] at hLow
  have hPart := sum_sdiff (f := fun x => G.degree x) (show A ∩ H ⊆ A from inter_subset_left)
  rw [sdiff_inter_self_left, hAH, sum_singleton, hpDegree] at hPart
  omega

#print axioms rank_eleven_unique_small_hub_leaf_impossible_of_no_nine
end Erdos151.Order67
