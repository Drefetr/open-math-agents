import Order67TenAnchorElevenLinks
import Order67TenAnchorElevenParity

/-! Exclude the eleven-vertex residual profiles at ten-anchor budget sixty-two. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_eleven_profiles_excluded {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2))) : False := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let N := ordinaryNeighbors (G := G) I
  let U := R.filter fun x => (N x).card = 1
  obtain ⟨a₀, ha₀, hp₀, hC₀⟩ := ten_anchor_eleven_has_baseline_size_two hG hNo14 hI hLocal hSize hR hEdges hGroups hCounts
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a₀)
  let S := R \ T
  obtain ⟨hEight, hThree, _, hSep, hNoBare⟩ := ten_anchor_eleven_baseline_geometry hG hNo14 hI hSize ha₀ hR hEdges hp₀ hC₀
  obtain ⟨hTwoBudget, hAtMostOne, hNoneWhenThree⟩ := ten_anchor_eleven_tight_ledger
    hG hNo14 hI hLocal hSize hR hEdges hGroups hCounts hNoBare
  have hT : T ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hS : S ⊆ R := sdiff_subset
  have hSep' : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := hSep
  have hU : U.card = ∑ a ∈ I, q a := (ordinaryUnique_card_sum I R).symm
  have hUOne : U.card ≤ 1 := hU.trans_le hAtMostOne
  let twos := I.filter fun a => p a = 2
  let threes := I.filter fun a => p a = 3
  let triangles := triangleAnchors G I S
  let pairs := threes \ triangles
  let K := twos ∪ pairs
  let L := fun a => T.filter (G.Adj a)
  have hTwos : twos.card = c 2 := (ten_anchor_group_count_eq_physical hNo14 hI hSize (2 : Fin 5)).symm
  have hThrees : threes.card = c 3 := (ten_anchor_group_count_eq_physical hNo14 hI hSize (3 : Fin 5)).symm
  have hLTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) :
      tenAnchorLink (G := G) I a ⊆ T ∧ (tenAnchorLink (G := G) I a).card ≤ 5 := by
    have h := hTwoBudget a ha hp
    have hq : q a = 0 := h.1
    have hc : crossContacts (G := G) I R a ≤ 4 := h.2
    refine ⟨ten_anchor_eleven_size_two_misses_triangle hG hNo14 hI hSize ha hR hT hEight hSep' hp hc, ?_⟩
    have hcap := ten_anchor_link_le_unique_add_five hG hNo14 hI hSize ha (by change 2 ≤ p a + q a; omega)
    change (tenAnchorLink (G := G) I a).card ≤ q a + 5 at hcap
    simpa [hq] using hcap
  have hLThree (a : Fin 67) (ha : a ∈ I) (hp : p a = 3) : (tenAnchorLink (G := G) I a).card ≤ 2 := by
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add, hp] at hOcc
    by_cases hZero : q a = 0
    · have h := ten_anchor_link_le_unique_add_two hG hNo14 hI hSize ha (by change 3 ≤ p a + q a; omega)
      change (tenAnchorLink (G := G) I a).card ≤ q a + 2 at h
      simpa [hZero] using h
    · have h := ten_anchor_link_le_unique hG hNo14 hI hSize ha (by change 4 ≤ p a + q a; omega)
      change (tenAnchorLink (G := G) I a).card ≤ q a at h
      omega
  have hLFour (a : Fin 67) (ha : a ∈ I) (hp : p a = 4) : tenAnchorLink (G := G) I a = ∅ := by
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add, hp] at hOcc
    have h := ten_anchor_link_le_unique hG hNo14 hI hSize ha (by change 4 ≤ p a + q a; omega)
    change (tenAnchorLink (G := G) I a).card ≤ q a at h
    exact card_eq_zero.mp (by omega)
  have hTriangleGroups (a : Fin 67) (ha : a ∈ triangles) : p a = 3 := by
    obtain ⟨haI, x, hx⟩ := mem_filter.mp ha
    obtain ⟨hxS, hax⟩ := mem_filter.mp hx
    have hxL : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hS hxS, hax⟩
    rcases hGroups a haI with h2 | h3 | h4
    · exact ((mem_sdiff.mp hxS).2 ((hLTwo a haI h2).1 hxL)).elim
    · exact h3
    · exact (notMem_empty x (hLFour a haI h4 ▸ hxL)).elim
  have hTriangleSub : triangles ⊆ threes := fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, hTriangleGroups a ha⟩
  have hPairsCard : pairs.card + triangles.card = c 3 :=
    (card_sdiff_add_card_eq_card hTriangleSub).trans hThrees
  have hKDis : Disjoint twos pairs := Finset.disjoint_left.mpr fun a ha hb => by
    have h2 : p a = 2 := (mem_filter.mp ha).2
    have h3 : p a = 3 := (mem_filter.mp (mem_sdiff.mp hb).1).2
    omega
  have hKactive (a : Fin 67) (ha : a ∈ I) (x : Fin 67) (hx : x ∈ T) (hax : G.Adj a x) : a ∈ K := by
    have hxL : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hT hx, hax⟩
    rcases hGroups a ha with h2 | h3 | h4
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h2⟩)
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha, h3⟩, ?_⟩)
      rintro hTri
      obtain ⟨_, y, hy⟩ := mem_filter.mp hTri
      obtain ⟨hyS, hay⟩ := mem_filter.mp hy
      have hyL : y ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hS hyS, hay⟩
      have hSub := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
      have hCl := ten_anchor_size_three_untouched_clique hNo14 hI hSize ha h3
      have hne : y ≠ x := fun he => (mem_sdiff.mp hyS).2 (he.symm ▸ hx)
      exact hSep' y hyS x hx (hCl (hSub hyL) (hSub hxL) hne)
    · exact (notMem_empty x (hLFour a ha h4 ▸ hxL)).elim
  have hKN (x : Fin 67) (hx : x ∈ T) : (K.filter fun a => x ∈ L a) = N x := by
    ext a
    constructor
    · intro h
      obtain ⟨ha, hL⟩ := mem_filter.mp h
      have haI : a ∈ I := (mem_union.mp ha).elim
        (fun he => (mem_filter.mp he).1) (fun he => (mem_filter.mp (mem_sdiff.mp he).1).1)
      exact mem_ordinaryNeighbors.mpr ⟨haI, (mem_filter.mp hL).2.symm⟩
    · intro h
      obtain ⟨ha, hAdj⟩ := mem_ordinaryNeighbors.mp h
      exact mem_filter.mpr ⟨hKactive a ha x hx hAdj.symm, mem_filter.mpr ⟨hx, hAdj.symm⟩⟩
  have hIncT : (∑ a ∈ K, (L a).card) = ∑ x ∈ T, (N x).card := by
    rw [link_incidence_sum K T L (fun _ _ => filter_subset _ _)]
    exact sum_congr rfl fun x hx => congrArg card (hKN x hx)
  have hUpperT : (∑ x ∈ T, (N x).card) ≤ 5 * c 2 + 2 * pairs.card := by
    rw [← hIncT, show K = twos ∪ pairs from rfl, sum_union hKDis]
    have h₂ : (∑ a ∈ twos, (L a).card) ≤ 5 * c 2 := by
      have h := sum_le_sum (s := twos) (fun a ha =>
        let h := mem_filter.mp ha
        (card_le_card (filter_subset_filter (G.Adj a) hT)).trans (hLTwo a h.1 h.2).2)
      simpa [hTwos, Nat.mul_comm] using h
    have h₃ : (∑ a ∈ pairs, (L a).card) ≤ 2 * pairs.card := by
      have h := sum_le_sum (s := pairs) (fun a ha =>
        let h := mem_filter.mp (mem_sdiff.mp ha).1
        (card_le_card (filter_subset_filter (G.Adj a) hT)).trans (hLThree a h.1 h.2))
      simpa [Nat.mul_comm] using h
    omega
  have hLower (V : Finset (Fin 67)) (hV : V ⊆ R) :
      2 * V.card ≤ (∑ x ∈ V, (N x).card) + (V.filter fun x => (N x).card = 1).card := by
    have hUnique : (V.filter fun x => (N x).card = 1).card =
        ∑ x ∈ V, if (N x).card = 1 then (1 : Nat) else 0 := by rw [← sum_filter]; simp
    rw [hUnique, ← sum_add_distrib]
    have hConst : 2 * V.card = ∑ _x ∈ V, (2 : Nat) := by simp [Nat.mul_comm]
    rw [hConst]
    apply sum_le_sum
    intro x hx
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp (hV hx)).1
    have hp : 0 < (N x).card := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    split <;> omega
  have hLowerT := hLower T hT
  have hUT : (T.filter fun x => (N x).card = 1).card ≤ U.card := card_le_card (filter_subset_filter _ hT)
  change T.card = 8 at hEight
  change S.card = 3 at hThree
  change c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) at hCounts
  rcases hCounts.2.2 with hFirst | hSecond
  · have hU0 : U.card = 0 := hU.trans (hNoneWhenThree hFirst.1)
    have hNone (x : Fin 67) (hx : x ∈ S) : (N x).card ≠ 1 := by
      intro he
      have h : x ∈ U := mem_filter.mpr ⟨hS hx, he⟩
      exact notMem_empty x (card_eq_zero.mp hU0 ▸ h)
    have hA := ten_anchor_triangle_anchors_ge_four_without_uniques hG hNo14 hI hLocal hSize hS hThree
      (fun x hx y hy => hNoBare x (hS hx) y (hS hy)) hTriangleGroups hNone
    change 4 ≤ triangles.card at hA
    omega
  · have hSome : ∃ x ∈ S, (N x).card = 1 := by
      by_contra hNot
      have hA := ten_anchor_triangle_anchors_ge_four_without_uniques hG hNo14 hI hLocal hSize hS hThree
        (fun x hx y hy => hNoBare x (hS hx) y (hS hy)) hTriangleGroups (fun x hx he => hNot ⟨x, hx, he⟩)
      change 4 ≤ triangles.card at hA
      omega
    obtain ⟨x, hxS, hxU⟩ := hSome
    have hxIn : x ∈ U := mem_filter.mpr ⟨hS hxS, hxU⟩
    have hNoneT : (T.filter fun y => (N y).card = 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyIn : y ∈ U := mem_filter.mpr ⟨hT (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
      have hne : x ≠ y := fun eq => (mem_sdiff.mp hxS).2 (eq.symm ▸ (mem_filter.mp hy).1)
      have hc := card_le_card (insert_subset hxIn (singleton_subset_iff.mpr hyIn))
      rw [show ({x, y} : Finset (Fin 67)).card = 2 by simp [hne]] at hc
      omega
    rw [hNoneT, card_empty, add_zero] at hLowerT
    have hLS : (∑ y ∈ S, (N y).card) ≤ 2 * triangles.card := by
      rw [show (∑ y ∈ S, (N y).card) = ∑ a ∈ I, (S.filter (G.Adj a)).card from ten_anchor_sum_ordinary_links I S]
      have hEq : (∑ a ∈ I, (S.filter (G.Adj a)).card) = ∑ a ∈ triangles, (S.filter (G.Adj a)).card := by
        symm
        apply sum_subset (filter_subset _ _)
        intro a ha hNot
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => hNot (mem_filter.mpr ⟨ha, h⟩)))
      rw [hEq]
      have h := sum_le_sum (s := triangles) (fun a ha =>
        (card_le_card (filter_subset_filter (G.Adj a) hS)).trans (hLThree a (mem_filter.mp ha).1 (hTriangleGroups a ha)))
      simpa [Nat.mul_comm] using h
    have hLowerS := hLower S hS
    have hUS : (S.filter fun x => (N x).card = 1).card ≤ U.card := card_le_card (filter_subset_filter _ hS)
    have hPairsThree : pairs.card = 3 := by omega
    have hSumT : (∑ x ∈ T, (N x).card) = 16 := by omega
    have hTwoCount : twos.card = 2 := hTwos.trans hSecond.1
    have hNMin (u : Fin 67) (hu : u ∈ T) : 2 ≤ (N u).card := by
      obtain ⟨a, ha, hAdj⟩ := hLocal.1 u (mem_residue.mp (hT hu)).1
      have hPos : 0 < (N u).card := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
      have h1 : (N u).card ≠ 1 := fun h => notMem_empty u (hNoneT ▸ mem_filter.mpr ⟨hu, h⟩)
      omega
    have hNCount (u : Fin 67) (hu : u ∈ T) : (N u).card = 2 := by
      have hEq : (∑ _u ∈ T, (2 : Nat)) = ∑ u ∈ T, (N u).card := by
        rw [sum_const, smul_eq_mul, hEight, hSumT]
      exact ((sum_eq_sum_iff_of_le hNMin).mp hEq u hu).symm
    let cap := fun a => if a ∈ twos then (5 : Nat) else 2
    have hCaps (a : Fin 67) (ha : a ∈ K) : (L a).card ≤ cap a := by
      have hSub : L a ⊆ tenAnchorLink (G := G) I a := filter_subset_filter _ hT
      rcases mem_union.mp ha with ha | ha
      · obtain ⟨haI, hp⟩ := mem_filter.mp ha
        simpa [cap, ha] using (card_le_card hSub).trans (hLTwo a haI hp).2
      · obtain ⟨haI, hp⟩ := mem_filter.mp (mem_sdiff.mp ha).1
        have hn : a ∉ twos := fun h => Finset.disjoint_left.mp hKDis h ha
        simpa [cap, hn] using (card_le_card hSub).trans (hLThree a haI hp)
    have hCapSum : (∑ a ∈ K, cap a) = 16 := by
      rw [show K = twos ∪ pairs from rfl, sum_union hKDis]
      have h1 : (∑ a ∈ twos, cap a) = ∑ _a ∈ twos, (5 : Nat) :=
        sum_congr rfl fun a ha => if_pos ha
      have h2 : (∑ a ∈ pairs, cap a) = ∑ _a ∈ pairs, (2 : Nat) :=
        sum_congr rfl fun _ ha => if_neg (fun h => Finset.disjoint_left.mp hKDis h ha)
      rw [h1, h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hTwoCount, hPairsThree]
    have hLExact := (sum_eq_sum_iff_of_le hCaps).mp (hIncT.trans (hSumT.trans hCapSum.symm))
    obtain ⟨a, b, hab, hAB⟩ := card_eq_two.mp hTwoCount
    have ha2 : a ∈ twos := by rw [hAB]; simp
    have hb2 : b ∈ twos := by rw [hAB]; simp
    have hLA : (L a).card = 5 := by simpa [cap, ha2] using hLExact a (mem_union_left _ ha2)
    have hLB : (L b).card = 5 := by simpa [cap, hb2] using hLExact b (mem_union_left _ hb2)
    refine eleven_two_fives_exact_pair_ledger_impossible T (L a) (L b) pairs L hEight
      (filter_subset _ _) (filter_subset _ _) hLA hLB ?_ ?_ ?_
    · intro j hj
      have hn : j ∉ twos := fun h => Finset.disjoint_left.mp hKDis h hj
      exact ⟨filter_subset _ _, by simpa [cap, hn] using hLExact j (mem_union_right _ hj)⟩
    · intro u hu
      have hSplit : (K.filter fun j => u ∈ L j).card =
          (twos.filter fun j => u ∈ L j).card + (pairs.filter fun j => u ∈ L j).card := by
        rw [show K = twos ∪ pairs from rfl, filter_union,
          card_union_of_disjoint (hKDis.mono (filter_subset _ _) (filter_subset _ _))]
      have hIndicators : (twos.filter fun j => u ∈ L j).card =
          (if u ∈ L a then 1 else 0) + (if u ∈ L b then 1 else 0) := by
        rw [hAB]
        by_cases hA : u ∈ L a <;> by_cases hB : u ∈ L b <;> simp [filter_insert, filter_singleton, hA, hB, hab]
      rw [hIndicators, hKN u hu, hNCount u hu] at hSplit
      exact hSplit.symm
    · intro j hj u hu v hv huv
      obtain ⟨hjI, hp3⟩ := mem_filter.mp (mem_sdiff.mp hj).1
      obtain ⟨huT, hju⟩ := mem_filter.mp hu
      obtain ⟨hvT, hjv⟩ := mem_filter.mp hv
      have hSub := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) j
      have huZ := hSub (mem_filter.mpr ⟨hT huT, hju⟩)
      have hvZ := hSub (mem_filter.mpr ⟨hT hvT, hjv⟩)
      obtain ⟨k, hk, huk, hvk⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize hjI hp3 huZ hvZ huv).resolve_left
        (hNoBare u (hT huT) v (hT hvT))
      have hkK := hKactive k (mem_of_mem_erase hk) u huT huk.symm
      have huL : u ∈ L k := mem_filter.mpr ⟨huT, huk.symm⟩
      have hvL : v ∈ L k := mem_filter.mpr ⟨hvT, hvk.symm⟩
      rcases mem_union.mp hkK with hk2 | hkP
      · rw [hAB] at hk2
        simp only [mem_insert, mem_singleton] at hk2
        rcases hk2 with rfl | rfl
        · exact Or.inl ⟨huL, hvL⟩
        · exact Or.inr (Or.inl ⟨huL, hvL⟩)
      · exact Or.inr (Or.inr ⟨k, mem_erase.mpr ⟨(mem_erase.mp hk).1, hkP⟩, huL, hvL⟩)

end Erdos151.Order67
