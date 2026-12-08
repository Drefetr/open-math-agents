import Order67BareEdges
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto

/-!
# Effective bare-degree bounds

At omitted highs the packing bound charges retained low contacts at the marked vertices
and shortages of high contacts at the other vertices.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- A symmetric irreflexive relation giving each vertex one partner pairs an even
number of vertices. -/
theorem even_card_of_unique_symmetric_partner
    {V : Type*} [Fintype V] (r : V → V → Prop)
    (hs : Std.Symm r) (hi : Std.Irrefl r) (hu : ∀ x, ∃! y, r x y) :
    Even (Fintype.card V) := by
  classical
  let J : SimpleGraph V := ⟨r, hs, hi⟩
  have hd (x : V) : J.degree x = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr (hu x)
  refine ⟨J.edgeFinset.card, ?_⟩
  simpa [hd, two_mul] using J.sum_degrees_eq_twice_card_edges

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The number of bare contacts from `v` into `I`. -/
noncomputable def bareContacts (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (I.filter (Bare G v)).card

/-- Bare contact counts add across the high and low parts of the selected set. -/
theorem bareContacts_partition {I H : Finset (Fin n)} (v : Fin n) :
    bareContacts G (I \ H) v + bareContacts G (I ∩ H) v = bareContacts G I v := by
  classical
  let L := I \ H
  let S := I ∩ H
  have hDisj : Disjoint L S := Finset.disjoint_left.mpr (by
    intro x hxL hxS
    exact (mem_sdiff.mp hxL).2 (mem_inter.mp hxS).2)
  have hUnion : L ∪ S = I := by
    ext x
    simp only [L, S, mem_union, mem_sdiff, mem_inter]
    tauto
  have hFilterDisj : Disjoint (L.filter (Bare G v)) (S.filter (Bare G v)) :=
    hDisj.mono (filter_subset _ _) (filter_subset _ _)
  change (L.filter (Bare G v)).card + (S.filter (Bare G v)).card = (I.filter (Bare G v)).card
  rw [← card_union_of_disjoint hFilterDisj, ← filter_union, hUnion]

private theorem reverseBare {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

/-- A sum of bare contact counts across two sets can be counted from either set. -/
theorem sum_bareContacts_comm (S T : Finset (Fin n)) :
    (∑ x ∈ S, bareContacts G T x) = ∑ y ∈ T, bareContacts G S y := by
  classical
  calc
    _ = ∑ x ∈ S, (T.bipartiteAbove (Bare G) x).card := by
      simp [bareContacts, bipartiteAbove]
    _ = ∑ y ∈ T, (S.bipartiteBelow (Bare G) y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      change (S.bipartiteBelow (Bare G) y).card = (S.filter (Bare G y)).card
      congr 1
      ext x
      simp only [mem_bipartiteBelow, mem_filter]
      exact and_congr_right (fun _ => ⟨reverseBare, reverseBare⟩)

/-- The crossing sum and shortages balance twice the number of recipients
and their total excess. -/
theorem sum_bareContacts_add_shortage_eq_twice_card_add_excess
    (I U : Finset (Fin n)) :
    (∑ v ∈ U, bareContacts G I v) + (∑ v ∈ U, (2 - bareContacts G I v)) =
      2 * U.card + ∑ v ∈ U, (bareContacts G I v - 2) := by
  have hTwo : (∑ _ ∈ U, (2 : ℕ)) = 2 * U.card := by simp [Nat.mul_comm]
  rw [← hTwo, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by omega

/-- An exclusive low uses one incidence in place of the possible five, so
each such low reduces the total high-to-low bare contact capacity by four. -/
theorem sum_bareContacts_add_four_mul_exclusive_le
    (H L : Finset (Fin n)) (hLow : ∀ x ∈ L, bareDegree G x ≤ 5) :
    (∑ v ∈ H, bareContacts G L v) +
        4 * (L.filter fun x => bareContacts G H x = 1).card ≤ 5 * L.card := by
  classical
  rw [sum_bareContacts_comm H L]
  let singleton (x : Fin n) : ℕ := if bareContacts G H x = 1 then 1 else 0
  have hCount : (∑ x ∈ L, singleton x) =
      (L.filter fun x => bareContacts G H x = 1).card := by
    unfold singleton
    rw [← sum_filter]
    simp
  have hFive : (∑ _ ∈ L, (5 : ℕ)) = 5 * L.card := by simp [Nat.mul_comm]
  rw [← hCount, mul_sum, ← sum_add_distrib, ← hFive]
  refine sum_le_sum ?_
  intro x hx
  have hSub : H.filter (Bare G x) ⊆ univ.filter (Bare G x) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩
  have hContact : bareContacts G H x ≤ 5 :=
    (show bareContacts G H x ≤ bareDegree G x from card_le_card hSub).trans (hLow x hx)
  unfold singleton
  split <;> omega

/-- If each residual vertex has at most two bare contacts into the support, their
number gives a total bound on the support's bare incidences into the residue. -/
theorem sum_bareContacts_le_twice_card {S R : Finset (Fin n)}
    (hCap : ∀ y ∈ R, bareContacts G S y ≤ 2) :
    (∑ x ∈ S, bareContacts G R x) ≤ 2 * R.card := by
  rw [sum_bareContacts_comm]
  simpa [Nat.mul_comm] using (sum_le_sum (s := R) hCap)

private theorem bareDegree_high_split {I H : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I ∩ H, bareDegree G x) =
      (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) +
        ∑ y ∈ H \ I, bareContacts G (I ∩ H) y := by
  classical
  let S := I ∩ H
  let Y := H \ I
  have hAt (x : Fin n) (hx : x ∈ S) :
      bareDegree G x = bareContacts G (univ \ H) x + (Y.bipartiteAbove (Bare G) x).card := by
    have hxI : x ∈ I := (mem_inter.mp hx).1
    let B := univ.filter (Bare G x)
    have hHigh : (B.filter fun y => y ∈ H) = Y.bipartiteAbove (Bare G) x := by
      ext y
      simp only [B, Y, mem_filter, mem_univ, true_and, mem_bipartiteAbove, mem_sdiff]
      exact ⟨fun ⟨hxy, hy⟩ => ⟨⟨hy, fun hyI => hI hxI hyI hxy.1.ne hxy.1⟩, hxy⟩,
        fun ⟨hy, hxy⟩ => ⟨hxy, hy.1⟩⟩
    have hLow : (B.filter fun y => y ∉ H) = (univ \ H).filter (Bare G x) := by
      ext y
      simp [B, and_comm]
    have hPart := card_filter_add_card_filter_not (s := B) (fun y => y ∈ H)
    rw [hHigh, hLow] at hPart
    simpa [B, bareDegree, bareContacts, Nat.add_comm] using hPart.symm
  have hCut : (∑ x ∈ S, (Y.bipartiteAbove (Bare G) x).card) = ∑ y ∈ Y, bareContacts G S y := by
    calc
      _ = ∑ y ∈ Y, (S.bipartiteBelow (Bare G) y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)
      _ = _ := by
        apply sum_congr rfl
        intro y _
        congr 1
        ext x
        simp only [mem_bipartiteBelow, mem_filter]
        exact and_congr_right (fun _ => ⟨reverseBare, reverseBare⟩)
  change (∑ x ∈ S, bareDegree G x) = (∑ x ∈ S, bareContacts G (univ \ H) x) +
    ∑ y ∈ Y, bareContacts G S y
  rw [sum_congr rfl hAt, sum_add_distrib, hCut]

/-- In an independent set all bare incidences cross to outsiders. -/
theorem bareDegree_sum_eq_outside_contacts {I : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I, bareDegree G x) = ∑ y ∈ univ \ I, bareContacts G I y := by
  classical
  simpa [bareContacts] using bareDegree_high_split (H := (univ : Finset (Fin n))) hI

/-- The bare-degree sum is the capped contact sum plus the excess above two. -/
theorem bareDegree_sum_eq_effective_add_excess {I : Finset (Fin n)} (hI : G.IsIndepSet I) :
    (∑ x ∈ I, bareDegree G x) =
      (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
  classical
  rw [bareDegree_sum_eq_outside_contacts hI, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  omega

/-- The effective sum charges each omitted high at most two of its contacts
to selected highs. Contacts to selected lows are paid from their bare degrees. -/
theorem effective_sum_le_capped_high_contacts {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) ≤
      (∑ x ∈ I \ H, bareDegree G x) +
      (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) +
      ∑ y ∈ H \ I, min (bareContacts G (I ∩ H) y) 2 := by
  classical
  have hDegree := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  have hDiff : I \ (I ∩ H) = I \ H := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hDiff, bareDegree_high_split hI, bareDegree_sum_eq_effective_add_excess hI] at hDegree
  have hExcess : (∑ y ∈ H \ I, (bareContacts G (I ∩ H) y - 2)) ≤
      ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
    calc
      _ ≤ ∑ y ∈ H \ I, (bareContacts G I y - 2) := by
        apply sum_le_sum
        intro y _
        have hPartition := bareContacts_partition (I := I) (H := H) (G := G) y
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩)
        (fun _ _ _ => Nat.zero_le _)
  have hCut : (∑ y ∈ H \ I, bareContacts G (I ∩ H) y) =
      (∑ y ∈ H \ I, min (bareContacts G (I ∩ H) y) 2) +
      ∑ y ∈ H \ I, (bareContacts G (I ∩ H) y - 2) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    omega
  rw [hCut] at hDegree
  omega

/-- The capped contact sum plus the number of one-contact outsiders is twice the
number of outsiders with a bare contact. -/
theorem effective_sum_add_bare_private_count (I : Finset (Fin n)) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ((univ \ I).filter fun y => bareContacts G I y = 1).card =
      2 * ((univ \ I).filter fun y => bareContacts G I y ≠ 0).card := by
  classical
  let O := univ \ I
  have hOne : ((O.filter fun y => bareContacts G I y = 1).card) =
      ∑ y ∈ O, if bareContacts G I y = 1 then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hTwo : 2 * ((O.filter fun y => bareContacts G I y ≠ 0).card) =
      ∑ y ∈ O, if bareContacts G I y ≠ 0 then 2 else 0 := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  change (∑ y ∈ O, min (bareContacts G I y) 2) + _ = _
  rw [hOne, hTwo, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hZero : bareContacts G I y = 0
  · simp [hZero]
  · by_cases hOne : bareContacts G I y = 1
    · simp [hOne]
    · rw [if_neg hOne, if_pos hZero]
      omega

/-- Each contact from a selected low to an omitted high uses the packing budget. -/
theorem effective_sum_add_low_contacts_to_highs_le {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hLow : ∀ v ∈ I \ H, bareDegree G v ≤ 5) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ∑ y ∈ H \ I, bareContacts G (I \ H) y ≤
      5 * (I \ H).card + (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) +
        2 * (H \ I).card := by
  classical
  let L := I \ H
  let S := I ∩ H
  let Y := H \ I
  have hDiff : I \ S = L := by
    ext v
    simp only [L, S, mem_sdiff, mem_inter]
    tauto
  have hParts := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [hDiff, bareDegree_high_split (H := H) hI] at hParts
  have hEach (y : Fin n) : bareContacts G S y + bareContacts G L y ≤
      2 + (bareContacts G I y - 2) := by
    have hPartition := bareContacts_partition (G := G) (I := I) (H := H) y
    change bareContacts G L y + bareContacts G S y = bareContacts G I y at hPartition
    omega
  have hCut := sum_le_sum (s := Y) (fun y _ => hEach y)
  rw [sum_add_distrib, sum_add_distrib] at hCut
  have hTwos : (∑ _y ∈ Y, (2 : ℕ)) = 2 * Y.card := by simp [Nat.mul_comm]
  rw [hTwos] at hCut
  have hSubset : Y ⊆ univ \ I := fun y hy => mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩
  have hExcess := sum_le_sum_of_subset_of_nonneg hSubset
    (f := fun y => bareContacts G I y - 2) (fun _ _ _ => Nat.zero_le _)
  have hLowSum := sum_le_sum (s := L) hLow
  have hFives : (∑ _x ∈ L, (5 : ℕ)) = 5 * L.card := by simp [Nat.mul_comm]
  rw [hFives] at hLowSum
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ y ∈ univ \ I, min (bareContacts G I y) 2) + (∑ y ∈ Y, bareContacts G L y) ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card
  change (∑ x ∈ L, bareDegree G x) +
    ((∑ x ∈ S, bareContacts G (univ \ H) x) + ∑ y ∈ Y, bareContacts G S y) =
      (∑ x ∈ I, bareDegree G x) at hParts
  omega

/-- Effective bare-degree cap with separate charges for marked and unmarked omissions. -/
theorem bare_packing_marked_cap {I H : Finset (Fin n)} (M : Finset (Fin n))
    (hI : G.IsIndepSet I) (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5) :
    (∑ x ∈ I, bareDegree G x) +
        (∑ y ∈ H \ I, if y ∈ M then bareContacts G (I \ H) y
          else 2 - bareContacts G (I ∩ H) y) ≤
      5 * (I \ H).card + (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) + 2 * (H \ I).card +
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
  classical
  let S := I ∩ H
  let L := I \ H
  let Y := H \ I
  let charge (y : Fin n) := if y ∈ M then bareContacts G L y else 2 - bareContacts G S y
  have hDisj : Disjoint L S := Finset.disjoint_left.mpr (by
    intro x hxL hxS
    exact (mem_sdiff.mp hxL).2 (mem_inter.mp hxS).2)
  have hUnion : L ∪ S = I := by
    ext x
    simp only [L, S, mem_union, mem_sdiff, mem_inter]
    tauto
  have hPoint (y : Fin n) : bareContacts G S y + charge y ≤ 2 + (bareContacts G I y - 2) := by
    have hSplit : bareContacts G L y + bareContacts G S y = bareContacts G I y :=
      bareContacts_partition y
    unfold charge
    by_cases hy : y ∈ M
    · rw [if_pos hy]
      omega
    · rw [if_neg hy]
      omega
  have hCharges := sum_le_sum (s := Y) (fun y _ => hPoint y)
  rw [sum_add_distrib, sum_add_distrib] at hCharges
  have hTwo : (∑ y ∈ Y, (2 : ℕ)) = 2 * Y.card := by simp [Nat.mul_comm]
  rw [hTwo] at hCharges
  have hOut : Y ⊆ univ \ I := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩
  have hExcess : (∑ y ∈ Y, (bareContacts G I y - 2)) ≤ ∑ y ∈ univ \ I, (bareContacts G I y - 2) :=
    sum_le_sum_of_subset_of_nonneg hOut (fun _ _ _ => Nat.zero_le _)
  have hLowSum : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    calc
      _ ≤ ∑ x ∈ L, (5 : ℕ) := sum_le_sum hLow
      _ = _ := by simp [Nat.mul_comm]
  have hDegree : (∑ x ∈ I, bareDegree G x) =
      (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareContacts G (univ \ H) x) +
        ∑ y ∈ Y, bareContacts G S y := by
    calc
      _ = ∑ x ∈ L ∪ S, bareDegree G x := by rw [hUnion]
      _ = _ := by rw [sum_union hDisj, bareDegree_high_split hI]; simp [S, Y, Nat.add_assoc]
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ Y, charge y) ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card +
      ∑ y ∈ univ \ I, (bareContacts G I y - 2)
  rw [hDegree]
  omega

/-- In a thirteen-set with fourteen available highs, two eight-spoke choices pay
for the floor 95. Any remaining choices pay for low contacts or high shortage. -/
theorem thirteen_eight_spoke_choice_budget {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    let selectedEight := ((I ∩ H).filter fun x => bareContacts G (univ \ H) x = 8).card
    2 + (∑ y ∈ H \ I, bareContacts G (I \ H) y) ≤ selectedEight ∧
      2 + (∑ y ∈ H \ I, (2 - bareContacts G (I ∩ H) y)) ≤ selectedEight := by
  classical
  let S := I ∩ H
  let selectedEight := (S.filter fun x => bareContacts G (univ \ H) x = 8).card
  change 2 + (∑ y ∈ H \ I, bareContacts G (I \ H) y) ≤ selectedEight ∧
    2 + (∑ y ∈ H \ I, (2 - bareContacts G S y)) ≤ selectedEight
  have hLowCard : (I \ H).card + S.card = 13 := by
    exact (card_sdiff_add_card_inter I H).trans hSize
  have hHighCard : (H \ I).card + S.card = 14 := by
    simpa [S, inter_comm H I, hHigh] using card_sdiff_add_card_inter H I
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) ≤ 7 * S.card + selectedEight := by
    calc
      _ ≤ ∑ x ∈ S, (7 + if bareContacts G (univ \ H) x = 8 then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have h := hSpokes x hx
        split <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [selectedEight, Nat.mul_comm]
  have hLowCap := effective_sum_add_low_contacts_to_highs_le hI hLow
  have hMarked := bare_packing_marked_cap (∅ : Finset (Fin n)) hI hLow
  simp only [notMem_empty, if_false] at hMarked
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ S, bareContacts G (univ \ H) x) ≤ 7 * S.card + selectedEight at hSpokeSum
  change _ ≤ 5 * (I \ H).card + (∑ x ∈ S, bareContacts G (univ \ H) x) +
    2 * (H \ I).card at hLowCap
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ H \ I, (2 - bareContacts G S y)) ≤
    5 * (I \ H).card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * (H \ I).card +
      ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hMarked
  constructor <;> omega

/-- A high outside a packed thirteen-set can retain low contacts only to the
extent paid for by eight-spoke highs other than that source. -/
theorem thirteen_retained_contacts_at_omitted_high {I H : Finset (Fin n)} {m : Fin n}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hmH : m ∈ H) (hmI : m ∉ I) :
    2 + bareContacts G (I \ H) m ≤
      ((H.erase m).filter fun x => bareContacts G (univ \ H) x = 8).card := by
  classical
  have hSource : m ∈ H \ I := mem_sdiff.mpr ⟨hmH, hmI⟩
  have hContact :
      bareContacts G (I \ H) m ≤ ∑ y ∈ H \ I, bareContacts G (I \ H) y :=
    single_le_sum (fun _ _ => Nat.zero_le _) hSource
  have hMany := (thirteen_eight_spoke_choice_budget hI hSize hHigh hLow hSpokes hFloor).1
  change 2 + (∑ y ∈ H \ I, bareContacts G (I \ H) y) ≤
    ((I ∩ H).filter fun x => bareContacts G (univ \ H) x = 8).card at hMany
  have hSubset :
      ((I ∩ H).filter fun x => bareContacts G (univ \ H) x = 8) ⊆
        ((H.erase m).filter fun x => bareContacts G (univ \ H) x = 8) := by
    intro x hx
    obtain ⟨hxIH, hEight⟩ := mem_filter.mp hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hxIH
    have hDifferent : x ≠ m := fun e => hmI (e ▸ hxI)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hDifferent, hxH⟩, hEight⟩
  exact (Nat.add_le_add_left hContact 2).trans (hMany.trans (card_le_card hSubset))

private theorem bareContacts_mono_finset {S T : Finset (Fin n)} (h : S ⊆ T) (v : Fin n) :
    bareContacts G S v ≤ bareContacts G T v := by
  classical
  exact card_le_card (filter_subset_filter _ h)

/-- For a thirteen-set with fourteen available highs, each selected eight-spoke
high beyond the first two pays for one unit of selected spoke deficit, omitted
high shortage, or excess beyond the high-only crossings. -/
theorem thirteen_eight_spoke_excess_budget {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    let S := I ∩ H
    let Y := H \ I
    let selectedEight := (S.filter fun x => bareContacts G (univ \ H) x = 8).card
    let deficit := ∑ x ∈ S, (7 - bareContacts G (univ \ H) x)
    let shortage := ∑ y ∈ Y, (2 - bareContacts G S y)
    let highExcess := ∑ y ∈ Y, (bareContacts G S y - 2)
    let totalExcess := ∑ y ∈ univ \ I, (bareContacts G I y - 2)
    2 + deficit + shortage + (totalExcess - highExcess) ≤ selectedEight := by
  classical
  dsimp only
  let S := I ∩ H
  let Y := H \ I
  have hLowCard : (I \ H).card + S.card = 13 :=
    (card_sdiff_add_card_inter I H).trans hSize
  have hHighCard : Y.card + S.card = 14 := by
    simpa [S, Y, inter_comm H I, hHigh] using card_sdiff_add_card_inter H I
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) hLow)
  have hSpokeSum :
      (∑ x ∈ S, bareContacts G (univ \ H) x) +
        (∑ x ∈ S, (7 - bareContacts G (univ \ H) x)) =
      7 * S.card + (S.filter fun x => bareContacts G (univ \ H) x = 8).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ x ∈ S, (7 + if bareContacts G (univ \ H) x = 8 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x hx
        split <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [Nat.mul_comm]
  have hIS : I \ S = I \ H := by
    ext x
    simp only [S, mem_sdiff, mem_inter]
    tauto
  have hDegree := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [hIS, bareDegree_high_split (H := H) hI] at hDegree
  change (∑ x ∈ I \ H, bareDegree G x) +
    ((∑ x ∈ S, bareContacts G (univ \ H) x) + ∑ y ∈ Y, bareContacts G S y) =
      ∑ x ∈ I, bareDegree G x at hDegree
  have hCross := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S Y
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hExcess :
      (∑ y ∈ Y, (bareContacts G S y - 2)) ≤
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
    calc
      _ ≤ ∑ y ∈ Y, (bareContacts G I y - 2) := sum_le_sum fun y _ =>
        Nat.sub_le_sub_right (bareContacts_mono_finset inter_subset_left y) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun y hy => mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩) (by omega)
  change 2 + (∑ x ∈ S, (7 - bareContacts G (univ \ H) x)) +
    (∑ y ∈ Y, (2 - bareContacts G S y)) +
    ((∑ y ∈ univ \ I, (bareContacts G I y - 2)) -
      ∑ y ∈ Y, (bareContacts G S y - 2)) ≤
    (S.filter fun x => bareContacts G (univ \ H) x = 8).card
  omega

/-- The thirteen-high analogue of `thirteen_eight_spoke_excess_budget`: with
thirteen available highs the baseline constant is four. -/
theorem thirteen_high_eight_spoke_excess_budget {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 13)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    let S := I ∩ H
    let Y := H \ I
    let selectedEight := (S.filter fun x => bareContacts G (univ \ H) x = 8).card
    let deficit := ∑ x ∈ S, (7 - bareContacts G (univ \ H) x)
    let shortage := ∑ y ∈ Y, (2 - bareContacts G S y)
    let highExcess := ∑ y ∈ Y, (bareContacts G S y - 2)
    let totalExcess := ∑ y ∈ univ \ I, (bareContacts G I y - 2)
    4 + deficit + shortage + (totalExcess - highExcess) ≤ selectedEight := by
  classical
  dsimp only
  let S := I ∩ H
  let Y := H \ I
  have hLowCard : (I \ H).card + S.card = 13 :=
    (card_sdiff_add_card_inter I H).trans hSize
  have hHighCard : Y.card + S.card = 13 := by
    simpa [S, Y, inter_comm H I, hHigh] using card_sdiff_add_card_inter H I
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) hLow)
  have hSpokeSum :
      (∑ x ∈ S, bareContacts G (univ \ H) x) +
        (∑ x ∈ S, (7 - bareContacts G (univ \ H) x)) =
      7 * S.card + (S.filter fun x => bareContacts G (univ \ H) x = 8).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ x ∈ S, (7 + if bareContacts G (univ \ H) x = 8 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x hx
        split <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [Nat.mul_comm]
  have hIS : I \ S = I \ H := by
    ext x
    simp only [S, mem_sdiff, mem_inter]
    tauto
  have hDegree := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [hIS, bareDegree_high_split (H := H) hI] at hDegree
  change (∑ x ∈ I \ H, bareDegree G x) +
    ((∑ x ∈ S, bareContacts G (univ \ H) x) + ∑ y ∈ Y, bareContacts G S y) =
      ∑ x ∈ I, bareDegree G x at hDegree
  have hCross := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S Y
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hExcess :
      (∑ y ∈ Y, (bareContacts G S y - 2)) ≤
        ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
    calc
      _ ≤ ∑ y ∈ Y, (bareContacts G I y - 2) := sum_le_sum fun y _ =>
        Nat.sub_le_sub_right (bareContacts_mono_finset inter_subset_left y) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun y hy => mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩) (by omega)
  have hEff := hRaw
  change (∑ x ∈ I, bareDegree G x) =
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
      ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hEff
  have hEffLower : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 := hFloor
  change 4 + (∑ x ∈ S, (7 - bareContacts G (univ \ H) x)) +
    (∑ y ∈ Y, (2 - bareContacts G S y)) +
    ((∑ y ∈ univ \ I, (bareContacts G I y - 2)) -
      ∑ y ∈ Y, (bareContacts G S y - 2)) ≤
    (S.filter fun x => bareContacts G (univ \ H) x = 8).card
  omega

/-- Separate the shortage of omitted eight-spoke highs from the rest of the
thirteen-set budget. Each high crossing to an omitted mark refunds one unit. -/
theorem thirteen_eight_spoke_budget_by_omitted_marks {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hMark : ∀ y ∈ H \ I, bareContacts G (univ \ H) y = 8 →
      bareContacts G (I ∩ H) y ≤ 1) :
    let M := H.filter fun y => bareContacts G (univ \ H) y = 8
    let S := I ∩ H
    let Y := H \ I
    let deficit := ∑ x ∈ S, (7 - bareContacts G (univ \ H) x)
    let shortage := ∑ y ∈ Y \ M, (2 - bareContacts G S y)
    let highExcess := ∑ y ∈ Y, (bareContacts G S y - 2)
    let totalExcess := ∑ y ∈ univ \ I, (bareContacts G I y - 2)
    2 + 2 * (M \ I).card + deficit + shortage + (totalExcess - highExcess) ≤
      (I ∩ M).card + ∑ y ∈ M \ I, bareContacts G S y := by
  classical
  dsimp only
  let M := H.filter fun y => bareContacts G (univ \ H) y = 8
  let S := I ∩ H
  let Y := H \ I
  let q (y : Fin n) := bareContacts G S y
  have hSelected : (S.filter fun y => bareContacts G (univ \ H) y = 8) = I ∩ M := by
    ext y
    simp only [M, S, mem_filter, mem_inter]
    tauto
  have hSub : M \ I ⊆ Y := by
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1, (mem_sdiff.mp hy).2⟩
  have hRest : Y \ (M \ I) = Y \ M := by
    ext y
    simp only [Y, mem_sdiff]
    tauto
  have hSplit := sum_sdiff (f := fun y => 2 - q y) hSub
  rw [hRest] at hSplit
  have hMarks : (∑ y ∈ M \ I, (2 - q y)) + (∑ y ∈ M \ I, q y) = 2 * (M \ I).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ M \ I, (2 : ℕ) := by
        apply sum_congr rfl
        intro y hy
        have hq := hMark y (hSub hy) (mem_filter.mp (mem_sdiff.mp hy).1).2
        change q y ≤ 1 at hq
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hBudget := thirteen_eight_spoke_excess_budget hI hSize hHigh hLow hSpokes hFloor
  change 2 + (∑ x ∈ S, (7 - bareContacts G (univ \ H) x)) + (∑ y ∈ Y, (2 - q y)) +
    ((∑ y ∈ univ \ I, (bareContacts G I y - 2)) - ∑ y ∈ Y, (q y - 2)) ≤
    (S.filter fun y => bareContacts G (univ \ H) y = 8).card at hBudget
  rw [hSelected] at hBudget
  change 2 + 2 * (M \ I).card + (∑ x ∈ S, (7 - bareContacts G (univ \ H) x)) +
    (∑ y ∈ Y \ M, (2 - q y)) +
    ((∑ y ∈ univ \ I, (bareContacts G I y - 2)) - ∑ y ∈ Y, (q y - 2)) ≤
    (I ∩ M).card + ∑ y ∈ M \ I, q y
  omega

/-- When the thirteen-set chooses exactly half the marks plus one, each chosen
nonmark has seven low spokes and all excess comes from high-only crossings. -/
theorem thirteen_eight_spoke_saturated_budget {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hMark : ∀ y ∈ H \ I, bareContacts G (univ \ H) y = 8 →
      bareContacts G (I ∩ H) y ≤ 1) :
    let M := H.filter fun y => bareContacts G (univ \ H) y = 8
    M.card + 2 = 2 * (I ∩ M).card →
      (∀ x ∈ (I ∩ H) \ M, bareContacts G (univ \ H) x = 7) ∧
        (∑ y ∈ univ \ I, (bareContacts G I y - 2)) =
          ∑ y ∈ H \ I, (bareContacts G (I ∩ H) y - 2) := by
  classical
  dsimp only
  let M := H.filter fun y => bareContacts G (univ \ H) y = 8
  let S := I ∩ H
  let Y := H \ I
  let deficit := ∑ x ∈ S, (7 - bareContacts G (univ \ H) x)
  let highExcess := ∑ y ∈ Y, (bareContacts G S y - 2)
  let totalExcess := ∑ y ∈ univ \ I, (bareContacts G I y - 2)
  intro hEquality
  change M.card + 2 = 2 * (I ∩ M).card at hEquality
  have hCard : (M \ I).card + (I ∩ M).card = M.card := by
    simpa [inter_comm] using card_sdiff_add_card_inter M I
  have hOmitted : (∑ y ∈ M \ I, bareContacts G S y) ≤ (M \ I).card := by
    calc
      _ ≤ ∑ _y ∈ M \ I, (1 : ℕ) := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hyM, hyI⟩ := mem_sdiff.mp hy
        obtain ⟨hyH, hyEight⟩ := mem_filter.mp hyM
        exact hMark y (mem_sdiff.mpr ⟨hyH, hyI⟩) hyEight
      _ = _ := by simp
  have hBudget := thirteen_eight_spoke_budget_by_omitted_marks hI hSize hHigh hLow hSpokes hFloor hMark
  change 2 + 2 * (M \ I).card + deficit + (∑ y ∈ Y \ M, (2 - bareContacts G S y)) +
    (totalExcess - highExcess) ≤ (I ∩ M).card + ∑ y ∈ M \ I, bareContacts G S y at hBudget
  have hExcess : highExcess ≤ totalExcess := by
    calc
      _ ≤ ∑ y ∈ Y, (bareContacts G I y - 2) := sum_le_sum fun y _ =>
        Nat.sub_le_sub_right (bareContacts_mono_finset inter_subset_left y) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun y hy => mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩) (by omega)
  constructor
  · intro x hx
    change x ∈ S \ M at hx
    have hSelected := (mem_sdiff.mp hx).1
    have hNotEight : bareContacts G (univ \ H) x ≠ 8 := fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_inter.mp hSelected).2, h⟩)
    have hSpoke := hSpokes x hSelected
    have hOneDeficit : 7 - bareContacts G (univ \ H) x ≤ deficit :=
      single_le_sum (f := fun y => 7 - bareContacts G (univ \ H) y)
        (fun _ _ => Nat.zero_le _) hSelected
    omega
  · change totalExcess = highExcess
    omega

/-- A discarded low witnessing two marked entrants spends excess on each
grade-ten source it serves and at least one third per marked leaf it serves. -/
theorem discarded_low_witness_excess {I M T L : Finset (Fin n)}
    (hM : M ⊆ I) (hT : T ⊆ I) (hDisjoint : Disjoint M T)
    (leafWitness tenWitness : Fin n → Finset (Fin n))
    (hLeaf : ∀ x ∈ L, ∀ v ∈ leafWitness x, v ∈ M ∧ Bare G x v)
    (hTen : ∀ x ∈ L, ∀ v ∈ tenWitness x, v ∈ T ∧ Bare G x v)
    (hLeafMarks : ∀ x ∈ L, 0 < (leafWitness x).card → 3 ≤ bareContacts G M x)
    (hTenMarks : ∀ x ∈ L, 0 < (tenWitness x).card → 2 ≤ bareContacts G M x) :
    3 * (∑ x ∈ L, (tenWitness x).card) + (∑ x ∈ L, (leafWitness x).card) ≤
      3 * ∑ x ∈ L, (bareContacts G I x - 2) := by
  classical
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hLeafCard : (leafWitness x).card ≤ bareContacts G M x :=
    card_le_card fun v hv => mem_filter.mpr (hLeaf x hx v hv)
  have hTenCard : (tenWitness x).card ≤ bareContacts G T x :=
    card_le_card fun v hv => mem_filter.mpr (hTen x hx v hv)
  have hSeparate : Disjoint (M.filter (Bare G x)) (T.filter (Bare G x)) :=
    hDisjoint.mono (filter_subset _ _) (filter_subset _ _)
  have hUnion : M.filter (Bare G x) ∪ T.filter (Bare G x) ⊆ I.filter (Bare G x) :=
    union_subset (filter_subset_filter _ hM) (filter_subset_filter _ hT)
  have hContacts : bareContacts G M x + bareContacts G T x ≤ bareContacts G I x := by
    have hCard := card_le_card hUnion
    rw [card_union_of_disjoint hSeparate] at hCard
    exact hCard
  by_cases hL : 0 < (leafWitness x).card
  · have := hLeafMarks x hx hL
    omega
  · by_cases hT' : 0 < (tenWitness x).card
    · have := hTenMarks x hx hT'
      omega
    · omega

/-- Assigning each selected source a discarded low that touches two selected
marks costs at least one unit of excess per source, even with repeated witnesses. -/
theorem discarded_low_witness_card_le_excess {I M T L : Finset (Fin n)}
    (hM : M ⊆ I) (hT : T ⊆ I) (hDisjoint : Disjoint M T)
    (witness : Fin n → Fin n) (hLow : ∀ x ∈ T, witness x ∈ L)
    (hBare : ∀ x ∈ T, Bare G (witness x) x)
    (hMarks : ∀ x ∈ T, 2 ≤ bareContacts G M (witness x)) :
    T.card ≤ ∑ y ∈ L, (bareContacts G I y - 2) := by
  classical
  let sources (y : Fin n) := T.filter fun x => witness x = y
  have hCount : T.card = ∑ y ∈ L, (sources y).card :=
    card_eq_sum_card_fiberwise hLow
  have hSource : ∀ y ∈ L, ∀ x ∈ sources y, x ∈ T ∧ Bare G y x := by
    intro y _ x hx
    obtain ⟨hxT, hxWitness⟩ := mem_filter.mp hx
    exact ⟨hxT, hxWitness ▸ hBare x hxT⟩
  have hTouches : ∀ y ∈ L, 0 < (sources y).card → 2 ≤ bareContacts G M y := by
    intro y _ hNonempty
    obtain ⟨x, hx⟩ := card_pos.mp hNonempty
    obtain ⟨hxT, hxWitness⟩ := mem_filter.mp hx
    exact hxWitness ▸ hMarks x hxT
  have hBudget := discarded_low_witness_excess (L := L) hM hT hDisjoint
    (fun _ => ∅) sources (by simp) hSource (by simp) hTouches
  simp only [card_empty, sum_const_zero, add_zero] at hBudget
  rw [← hCount] at hBudget
  omega

/-- When each omitted eight-spoke high has at most one high crossing, a thirteen-set
chooses at least half the marks plus one. At equality the omitted marks each have one
high crossing and every other omitted high has at least two. -/
theorem thirteen_eight_spoke_mark_bound {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hMark : ∀ y ∈ H \ I, bareContacts G (univ \ H) y = 8 →
      bareContacts G (I ∩ H) y ≤ 1) :
    let M := H.filter fun y => bareContacts G (univ \ H) y = 8
    M.card + 2 ≤ 2 * (I ∩ M).card ∧
      (M.card + 2 = 2 * (I ∩ M).card → ∀ y ∈ H \ I,
        if y ∈ M then bareContacts G (I ∩ H) y = 1 else 2 ≤ bareContacts G (I ∩ H) y) := by
  classical
  let M := H.filter fun y => bareContacts G (univ \ H) y = 8
  let Y := H \ I
  let shortage (y : Fin n) := 2 - bareContacts G (I ∩ H) y
  let charge (y : Fin n) : ℕ := if y ∈ M then 1 else 0
  have hSelected : ((I ∩ H).filter fun y => bareContacts G (univ \ H) y = 8) = I ∩ M := by
    ext y
    simp only [M, mem_filter, mem_inter]
    tauto
  have hOmitted : Y.filter (· ∈ M) = M \ I := by
    ext y
    simp only [Y, M, mem_filter, mem_sdiff]
    tauto
  have hChargeSum : (∑ y ∈ Y, charge y) = (M \ I).card := by
    unfold charge
    rw [← sum_filter, hOmitted]
    simp
  have hPoint (y : Fin n) (hy : y ∈ Y) : charge y ≤ shortage y := by
    by_cases hm : y ∈ M
    · have hCross := hMark y hy (mem_filter.mp hm).2
      simp only [charge, hm, if_true, shortage]
      omega
    · simp [charge, hm]
  have hSlack : (M \ I).card + (∑ y ∈ Y, (shortage y - charge y)) = ∑ y ∈ Y, shortage y := by
    rw [← hChargeSum, ← sum_add_distrib]
    exact sum_congr rfl fun y hy => by have := hPoint y hy; omega
  have hBudget := (thirteen_eight_spoke_choice_budget hI hSize hHigh hLow hSpokes hFloor).2
  change 2 + (∑ y ∈ Y, shortage y) ≤
    ((I ∩ H).filter fun y => bareContacts G (univ \ H) y = 8).card at hBudget
  rw [hSelected] at hBudget
  have hCard : (M \ I).card + (I ∩ M).card = M.card := by
    simpa [inter_comm] using card_sdiff_add_card_inter M I
  change M.card + 2 ≤ 2 * (I ∩ M).card ∧
    (M.card + 2 = 2 * (I ∩ M).card → ∀ y ∈ Y,
      if y ∈ M then bareContacts G (I ∩ H) y = 1 else 2 ≤ bareContacts G (I ∩ H) y)
  refine ⟨by omega, ?_⟩
  intro hEq y hy
  have hSingle := single_le_sum (s := Y) (f := fun v => shortage v - charge v)
    (fun _ _ => Nat.zero_le _) hy
  have hExact : shortage y = charge y := by
    have := hPoint y hy
    omega
  by_cases hm : y ∈ M
  · simp only [shortage, charge, hm, if_true] at hExact
    simpa only [hm, if_true] using (show bareContacts G (I ∩ H) y = 1 by omega)
  · simp only [shortage, charge, hm, if_false] at hExact
    simpa only [hm, if_false] using (show 2 ≤ bareContacts G (I ∩ H) y by omega)

/-- With exactly three eight-spoke highs available, a packed thirteen-set
chooses all three and has one unit left for the three charges. -/
theorem thirteen_three_eight_spoke_budget {I H : Finset (Fin n)}
    (hI : G.IsIndepSet I) (hSize : I.card = 13) (hHigh : H.card = 14)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 95 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hMark : ∀ y ∈ H \ I, bareContacts G (univ \ H) y = 8 →
      bareContacts G (I ∩ H) y ≤ 1) :
    let M := H.filter fun y => bareContacts G (univ \ H) y = 8
    let S := I ∩ H
    let Y := H \ I
    let deficit := ∑ x ∈ S, (7 - bareContacts G (univ \ H) x)
    let shortage := ∑ y ∈ Y, (2 - bareContacts G S y)
    let highExcess := ∑ y ∈ Y, (bareContacts G S y - 2)
    let totalExcess := ∑ y ∈ univ \ I, (bareContacts G I y - 2)
    M.card = 3 → M ⊆ I ∧ deficit + shortage + (totalExcess - highExcess) ≤ 1 := by
  classical
  dsimp only
  let M := H.filter fun y => bareContacts G (univ \ H) y = 8
  intro hCount
  change M.card = 3 at hCount
  have hBound := (thirteen_eight_spoke_mark_bound hI hSize hHigh hLow hSpokes hFloor hMark).1
  change M.card + 2 ≤ 2 * (I ∩ M).card at hBound
  have hChosen : I ∩ M = M := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hFilter : ((I ∩ H).filter fun y => bareContacts G (univ \ H) y = 8) = I ∩ M := by
    ext y
    simp only [M, mem_filter, mem_inter]
    tauto
  have hBudget := thirteen_eight_spoke_excess_budget hI hSize hHigh hLow hSpokes hFloor
  dsimp only at hBudget
  rw [hFilter, hChosen, hCount] at hBudget
  refine ⟨?_, by omega⟩
  change M ⊆ I
  exact hChosen ▸ inter_subset_left

/-- The selected low vertices that were bare neighbors of the mark. -/
noncomputable def bareRetainedLows (G : SimpleGraph (Fin n))
    (H I : Finset (Fin n)) (m : Fin n) : Finset (Fin n) := by
  classical
  exact (I \ H).filter (Bare G m)

/-- The excess after paying for the center and for the high crossings at every other high. -/
noncomputable def bareRemainingExcess (G : SimpleGraph (Fin n))
    (H I : Finset (Fin n)) (m : Fin n) : ℕ :=
  (∑ j ∈ (univ \ I).erase m, (bareContacts G I j - 2)) -
    ∑ j ∈ (H \ I).erase m, (bareContacts G (I ∩ H) j - 2)

/-- Retained-low contacts to other marks use their own high-crossing shortages first.
Any additional contacts use the remaining excess of the terminal. -/
theorem sum_bareContacts_retained_le_shortage_add_remaining_excess
    {I H M : Finset (Fin n)} {m : Fin n} (hI : G.IsIndepSet I) (hM : M ⊆ H) :
    (∑ j ∈ M.erase m, bareContacts G (bareRetainedLows G H I m) j) ≤
      (∑ j ∈ (M \ I).erase m, (2 - bareContacts G (I ∩ H) j)) +
        bareRemainingExcess G H I m := by
  classical
  let R := bareRetainedLows G H I m
  let S := I ∩ H
  let U := (M \ I).erase m
  let V := (H \ I).erase m
  let O := (univ \ I).erase m
  let full (j : Fin n) := bareContacts G I j - 2
  let high (j : Fin n) := bareContacts G S j - 2
  have hUV : U ⊆ V := by
    intro j hj
    obtain ⟨jne, hj⟩ := mem_erase.mp hj
    obtain ⟨hjM, hjI⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨jne, mem_sdiff.mpr ⟨hM hjM, hjI⟩⟩
  have hVO : V ⊆ O := by
    intro j hj
    obtain ⟨jne, hj⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨jne, mem_sdiff.mpr ⟨mem_univ j, (mem_sdiff.mp hj).2⟩⟩
  have hSum : (∑ j ∈ U, bareContacts G R j) = ∑ j ∈ M.erase m, bareContacts G R j := by
    apply sum_subset
    · intro j hj
      obtain ⟨jne, hj⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨jne, (mem_sdiff.mp hj).1⟩
    · intro j hj hjU
      obtain ⟨jne, hjM⟩ := mem_erase.mp hj
      have hjI : j ∈ I := by
        by_contra hOut
        exact hjU (mem_erase.mpr ⟨jne, mem_sdiff.mpr ⟨hjM, hOut⟩⟩)
      change (R.filter (Bare G j)).card = 0
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxBare
      have hxI : x ∈ I := (mem_sdiff.mp (mem_filter.mp hx).1).1
      exact hI hjI hxI hxBare.1.ne hxBare.1
  have hEach (j : Fin n) : bareContacts G R j ≤ (2 - bareContacts G S j) + (full j - high j) := by
    have hSubset : R ⊆ I \ H := filter_subset _ _
    have hMono := bareContacts_mono_finset (G := G) hSubset j
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) j
    change bareContacts G (I \ H) j + bareContacts G S j = bareContacts G I j at hPart
    dsimp [full, high]
    omega
  have hCharge := sum_le_sum (s := U) fun j _ => hEach j
  rw [sum_add_distrib, hSum] at hCharge
  have hHigh (j : Fin n) : high j ≤ full j :=
    Nat.sub_le_sub_right (bareContacts_mono_finset inter_subset_left j) _
  have hAdd : (∑ j ∈ V, high j) + (∑ j ∈ V, (full j - high j)) = ∑ j ∈ V, full j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by have := hHigh j; omega
  have hDiff := sum_le_sum_of_subset_of_nonneg hUV
    (f := fun j => full j - high j) (fun _ _ _ => Nat.zero_le _)
  have hFull := sum_le_sum_of_subset_of_nonneg hVO (f := full) (fun _ _ _ => Nat.zero_le _)
  change (∑ j ∈ M.erase m, bareContacts G R j) ≤ (∑ j ∈ U, (2 - bareContacts G S j)) +
    ((∑ j ∈ O, full j) - (∑ j ∈ V, high j))
  omega

/-- The effective degree floor at a terminal bounds the sum of its retained spokes,
chosen deficits, omitted high-crossing shortages and remaining excess. -/
theorem bare_terminal_remaining_excess_cap {I H : Finset (Fin n)} {m : Fin n} {floor : ℕ}
    (hI : G.IsIndepSet I) (hmH : m ∈ H) (hmI : m ∉ I)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ j ∈ univ \ I, min (bareContacts G I j) 2) :
    floor + (bareRetainedLows G H I m).card +
        (∑ x ∈ I ∩ H, (8 - bareContacts G (univ \ H) x)) +
        (∑ j ∈ (H \ I).erase m, (2 - bareContacts G (I ∩ H) j)) +
        bareRemainingExcess G H I m ≤ 5 * I.card + (I ∩ H).card + 2 * H.card := by
  classical
  let S := I ∩ H
  let L := I \ H
  let Y := H \ I
  let U := Y.erase m
  let O := (univ \ I).erase m
  have hmY : m ∈ Y := mem_sdiff.mpr ⟨hmH, hmI⟩
  have hmOut : m ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ m, hmI⟩
  have hYCard : U.card + 1 = Y.card := card_erase_add_one hmY
  have hICard : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHCard : Y.card + S.card = H.card := by
    simpa [S, Y, inter_comm] using card_sdiff_add_card_inter H I
  have hLowSum : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := L) hLow)
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) +
      (∑ x ∈ S, (8 - bareContacts G (univ \ H) x)) = 8 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (8 : ℕ) := sum_congr rfl fun x hx => by have := hSpokes x hx; omega
      _ = _ := by simp [Nat.mul_comm]
  have hIS : I \ S = L := by
    ext x
    simp only [S, L, mem_sdiff, mem_inter]
    tauto
  have hDegree := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [hIS, bareDegree_high_split (H := H) hI] at hDegree
  change (∑ x ∈ L, bareDegree G x) +
    ((∑ x ∈ S, bareContacts G (univ \ H) x) + ∑ j ∈ Y, bareContacts G S j) =
      ∑ x ∈ I, bareDegree G x at hDegree
  have hCross : (∑ j ∈ U, bareContacts G S j) +
      (∑ j ∈ U, (2 - bareContacts G S j)) =
        2 * U.card + ∑ j ∈ U, (bareContacts G S j - 2) :=
    sum_bareContacts_add_shortage_eq_twice_card_add_excess S U
  have hCrossAll : (∑ j ∈ U, bareContacts G S j) + bareContacts G S m =
      ∑ j ∈ Y, bareContacts G S j := sum_erase_add Y (bareContacts G S) hmY
  have hExcessAll : (∑ j ∈ O, (bareContacts G I j - 2)) + (bareContacts G I m - 2) =
      ∑ j ∈ univ \ I, (bareContacts G I j - 2) :=
    sum_erase_add (univ \ I) (fun j => bareContacts G I j - 2) hmOut
  have hCenter := bareContacts_partition (G := G) (I := I) (H := H) m
  change (bareRetainedLows G H I m).card + bareContacts G S m = bareContacts G I m at hCenter
  have hExtra : (∑ j ∈ U, (bareContacts G S j - 2)) ≤ ∑ j ∈ O, (bareContacts G I j - 2) := by
    calc
      _ ≤ ∑ j ∈ U, (bareContacts G I j - 2) := sum_le_sum fun j _ =>
        Nat.sub_le_sub_right (bareContacts_mono_finset inter_subset_left j) _
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨jne, hj⟩ := mem_erase.mp hj
          exact mem_erase.mpr ⟨jne, mem_sdiff.mpr ⟨mem_univ j, (mem_sdiff.mp hj).2⟩⟩
        · exact fun _ _ _ => Nat.zero_le _
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change floor + (bareRetainedLows G H I m).card +
    (∑ x ∈ S, (8 - bareContacts G (univ \ H) x)) +
    (∑ j ∈ U, (2 - bareContacts G S j)) +
    ((∑ j ∈ O, (bareContacts G I j - 2)) - ∑ j ∈ U, (bareContacts G S j - 2)) ≤
      5 * I.card + S.card + 2 * H.card
  omega

/-- At a seven-high order-twelve terminal of an eight-spoke mark, each
selected nonmark costs twice in the combined deficit and shortage count. -/
theorem twelve_eight_spoke_leaf_budget {I H : Finset (Fin n)} {m : Fin n}
    (hI : G.IsIndepSet I) (hSize : I.card = 12) (hHigh : H.card = 14)
    (hWidth : (I ∩ H).card = 7) (hmH : m ∈ H) (hmI : m ∉ I)
    (hmSpokes : bareContacts G (univ \ H) m = 8)
    (hRetained : 5 ≤ (bareRetainedLows G H I m).card)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : 84 ≤ ∑ j ∈ univ \ I, min (bareContacts G I j) 2)
    (hMark : ∀ y ∈ H \ I, bareContacts G (univ \ H) y = 8 →
      bareContacts G (I ∩ H) y ≤ 1) :
    let M := H.filter fun y => bareContacts G (univ \ H) y = 8
    let W := (I ∩ H) \ M
    M.card + 2 * W.card ≤ 14 ∧
      (M.card + 2 * W.card = 14 →
        (∑ x ∈ I ∩ H, (8 - bareContacts G (univ \ H) x)) = W.card ∧
        (∑ j ∈ (H \ I).erase m, (2 - bareContacts G (I ∩ H) j)) = ((M \ I).erase m).card ∧
        bareRemainingExcess G H I m = 0) := by
  classical
  let M := H.filter fun y => bareContacts G (univ \ H) y = 8
  let S := I ∩ H
  let W := S \ M
  let U := (H \ I).erase m
  let O := (M \ I).erase m
  let deficit (x : Fin n) := 8 - bareContacts G (univ \ H) x
  let shortage (x : Fin n) := 2 - bareContacts G S x
  have hmM : m ∈ M := mem_filter.mpr ⟨hmH, hmSpokes⟩
  have hMS : M ⊆ H := filter_subset _ _
  have hS : S ∩ M = M ∩ I := by
    ext x
    simp only [S, mem_inter]
    exact ⟨fun ⟨⟨hi, _⟩, hm⟩ => ⟨hm, hi⟩, fun ⟨hm, hi⟩ => ⟨⟨hi, hMS hm⟩, hm⟩⟩
  have hW : W.card + (M ∩ I).card = 7 := by
    have h := card_sdiff_add_card_inter S M
    rw [hS, hWidth] at h
    exact h
  have hO : O.card + 1 + (M ∩ I).card = M.card := by
    rw [card_erase_add_one (mem_sdiff.mpr ⟨hmM, hmI⟩ : m ∈ M \ I)]
    exact card_sdiff_add_card_inter M I
  have hDeficit : W.card ≤ ∑ x ∈ S, deficit x := by
    calc
      W.card = ∑ _x ∈ W, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ W, deficit x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxS, hxM⟩ := mem_sdiff.mp hx
        have hne : bareContacts G (univ \ H) x ≠ 8 :=
          fun h => hxM (mem_filter.mpr ⟨(mem_inter.mp hxS).2, h⟩)
        have hle := hSpokes x hxS
        change 1 ≤ 8 - bareContacts G (univ \ H) x
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hShortage : O.card ≤ ∑ y ∈ U, shortage y := by
    have hSub : O ⊆ U := by
      intro x hx
      obtain ⟨hne, hmem⟩ := mem_erase.mp hx
      obtain ⟨hm, hi⟩ := mem_sdiff.mp hmem
      exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hMS hm, hi⟩⟩
    calc
      O.card = ∑ _y ∈ O, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ O, shortage y := by
        apply sum_le_sum
        intro y hy
        have hSpoke := (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hy).2).1).2
        have hle := hMark y (mem_erase.mp (hSub hy)).2 hSpoke
        change bareContacts G S y ≤ 1 at hle
        change 1 ≤ 2 - bareContacts G S y
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hBudget := bare_terminal_remaining_excess_cap hI hmH hmI hLow hSpokes hFloor
  rw [hSize, hWidth, hHigh] at hBudget
  change 84 + (bareRetainedLows G H I m).card + (∑ x ∈ S, deficit x) +
    (∑ y ∈ U, shortage y) + bareRemainingExcess G H I m ≤ 95 at hBudget
  change M.card + 2 * W.card ≤ 14 ∧
    (M.card + 2 * W.card = 14 → (∑ x ∈ S, deficit x) = W.card ∧
      (∑ y ∈ U, shortage y) = O.card ∧ bareRemainingExcess G H I m = 0)
  refine ⟨by omega, fun h => ⟨by omega, by omega, by omega⟩⟩

/-- If one mark uses all bare excess, every other outsider has at most two bare contacts. -/
theorem bareContacts_le_two_of_concentrated_excess {I : Finset (Fin n)} {mark v : Fin n}
    (hMark : mark ∉ I) (hOut : v ∉ I) (hDifferent : v ≠ mark)
    (hExcess : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = bareContacts G I mark - 2) :
    bareContacts G I v ≤ 2 := by
  classical
  have hBoth := add_le_sum (s := univ \ I) (f := fun y => bareContacts G I y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hOut⟩)
    (mem_sdiff.mpr ⟨mem_univ mark, hMark⟩) hDifferent
  omega

/-- With excess concentrated at the mark, another vertex cannot be bare to more
than two members of an independent support. -/
theorem card_le_two_of_bare_to_concentrated_excess_support
    {I S : Finset (Fin n)} {mark v : Fin n}
    (hI : G.IsIndepSet I) (hMark : mark ∉ I) (hDifferent : v ≠ mark)
    (hSI : S ⊆ I) (hBare : ∀ x ∈ S, Bare G v x)
    (hExcess : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = bareContacts G I mark - 2) :
    S.card ≤ 2 := by
  classical
  by_cases hEmpty : S = ∅
  · simp [hEmpty]
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
  have hxAdj := (hBare x hx).1
  have hOut : v ∉ I := fun hv => hI hv (hSI hx) hxAdj.ne hxAdj
  have hCap := bareContacts_le_two_of_concentrated_excess hMark hOut hDifferent hExcess
  have hSub : S ⊆ I.filter (Bare G v) :=
    fun y hy => mem_filter.mpr ⟨hSI hy, hBare y hy⟩
  exact (show S.card ≤ bareContacts G I v from card_le_card hSub).trans hCap

/-- A high with two selected high contacts misses every selected low bare when the
mark uses all excess. -/
theorem bareContacts_low_eq_zero_of_two_high_of_concentrated_excess
    {I H : Finset (Fin n)} {mark v : Fin n} (hMark : mark ∉ I) (hOut : v ∉ I)
    (hDifferent : v ≠ mark) (hHigh : 2 ≤ bareContacts G (I ∩ H) v)
    (hExcess : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = bareContacts G I mark - 2) :
    bareContacts G (I \ H) v = 0 := by
  have hCap := bareContacts_le_two_of_concentrated_excess hMark hOut hDifferent hExcess
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) v
  omega

/-- When the marked excess and the other omitted vertices' high-only excess
exhaust the total, an off-mark outsider with two high contacts has no low contact. -/
theorem bareContacts_low_eq_zero_of_two_high_of_saturated_excess
    {I H : Finset (Fin n)} {mark v : Fin n} (hOut : v ∉ I)
    (hDifferent : v ≠ mark) (hHigh : 2 ≤ bareContacts G (I ∩ H) v)
    (hExcess : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) =
      ∑ y ∈ univ \ I, if y = mark then bareContacts G I y - 2
        else bareContacts G (I ∩ H) y - 2) :
    bareContacts G (I \ H) v = 0 := by
  classical
  let baseline (y : Fin n) := if y = mark then bareContacts G I y - 2
    else bareContacts G (I ∩ H) y - 2
  change (∑ y ∈ univ \ I, (bareContacts G I y - 2)) =
    ∑ y ∈ univ \ I, baseline y at hExcess
  have hLe (y : Fin n) : baseline y ≤ bareContacts G I y - 2 := by
    by_cases hy : y = mark
    · simp [baseline, hy]
    · simp only [baseline, hy, if_false]
      have hSplit := bareContacts_partition (G := G) (I := I) (H := H) y
      omega
  have hEqual : bareContacts G I v - 2 = baseline v := by
    apply le_antisymm _ (hLe v)
    by_contra! hStrict
    have hv : v ∈ univ \ I := by simp [hOut]
    have hLess := sum_lt_sum (s := univ \ I) (fun y _ => hLe y) ⟨v, hv, hStrict⟩
    exact (not_lt_of_ge hExcess.le) hLess
  have hOff : bareContacts G I v - 2 = bareContacts G (I ∩ H) v - 2 := by
    simpa [baseline, hDifferent] using hEqual
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) v
  omega

/-- When every other mark already has two high contacts to a saturated support,
the marked low spokes are disjoint across the supports. -/
theorem card_mul_le_of_concentrated_excess_low_spokes {A H L : Finset (Fin n)}
    (I : Fin n → Finset (Fin n)) (m : ℕ)
    (hOmit : ∀ u ∈ A, Disjoint A (I u))
    (hLow : ∀ u ∈ A, I u \ H ⊆ L)
    (hSize : ∀ u ∈ A, (I u \ H).card = m)
    (hSpokes : ∀ u ∈ A, ∀ x ∈ I u \ H, Bare G u x)
    (hTwo : ∀ u ∈ A, ∀ v ∈ A, v ≠ u → 2 ≤ bareContacts G (I u ∩ H) v)
    (hExcess : ∀ u ∈ A,
      (∑ y ∈ univ \ I u, (bareContacts G (I u) y - 2)) = bareContacts G (I u) u - 2) :
    A.card * m ≤ L.card := by
  classical
  have hDisjoint : (A : Set (Fin n)).PairwiseDisjoint (fun u => I u \ H) := by
    intro u hu v hv hne
    have huOut : u ∉ I u := fun h => Finset.disjoint_left.mp (hOmit u hu) hu h
    have hvOut : v ∉ I u := fun h => Finset.disjoint_left.mp (hOmit u hu) hv h
    have hZero := bareContacts_low_eq_zero_of_two_high_of_concentrated_excess
      huOut hvOut hne.symm (hTwo u hu v hv hne.symm) (hExcess u hu)
    apply Finset.disjoint_left.mpr
    intro x hxu hxv
    have hPositive : 0 < bareContacts G (I u \ H) v := by
      apply card_pos.mpr
      exact ⟨x, mem_filter.mpr ⟨hxu, hSpokes v hv x hxv⟩⟩
    omega
  have hUnion : A.biUnion (fun u => I u \ H) ⊆ L := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    exact hLow u hu hxu
  have hCount := card_le_card hUnion
  rw [card_biUnion hDisjoint] at hCount
  calc
    _ = ∑ _u ∈ A, m := by simp [Nat.mul_comm]
    _ = ∑ u ∈ A, (I u \ H).card := sum_congr rfl fun u hu => (hSize u hu).symm
    _ ≤ L.card := hCount

/-- Excesses at two distinct omitted vertices both reduce the effective sum. -/
theorem effective_sum_add_two_excess_le_bare_sum {I : Finset (Fin n)} {v w : Fin n}
    (hI : G.IsIndepSet I) (hv : v ∉ I) (hw : w ∉ I) (hne : v ≠ w) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) + (bareContacts G I v - 2) +
      (bareContacts G I w - 2) ≤ ∑ y ∈ I, bareDegree G y := by
  classical
  have hExcess := add_le_sum (s := univ \ I) (f := fun y => bareContacts G I y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
    (mem_sdiff.mpr ⟨mem_univ w, hw⟩) hne
  rw [bareDegree_sum_eq_effective_add_excess hI]
  omega

/-- With no excess off the mark and no shortages at unmarked highs, each such high
has exactly two high contacts and no low contacts. -/
theorem bareContacts_eq_two_of_concentrated_excess_and_no_shortage
    {I H : Finset (Fin n)} {mark v : Fin n} (hMark : mark ∉ I) (hv : v ∈ H \ insert mark I)
    (hExcess : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = bareContacts G I mark - 2)
    (hShortages : (∑ y ∈ H \ insert mark I, (2 - bareContacts G (I ∩ H) y)) = 0) :
    bareContacts G (I ∩ H) v = 2 ∧ bareContacts G (I \ H) v = 0 := by
  classical
  have hNotIn := (mem_sdiff.mp hv).2
  have hOut : v ∉ I := fun h => hNotIn (mem_insert_of_mem h)
  have hDifferent : v ≠ mark := fun h => hNotIn (mem_insert.mpr (Or.inl h))
  have hCap := bareContacts_le_two_of_concentrated_excess hMark hOut hDifferent hExcess
  have hShortage := single_le_sum (s := H \ insert mark I) (f := fun y => 2 - bareContacts G (I ∩ H) y)
    (fun _ _ => Nat.zero_le _) hv
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) v
  omega

end Erdos151.Order67
