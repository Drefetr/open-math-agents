import Order67EightHighNineGrades
import Order67TenAnchorLinkCaps

/-! Grade bounds for nine highs at ordinary independence nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- A seven-set in a fifty-nine-vertex induced graph can be enlarged while
retaining its distinguished anchor when the other six anchors have internal
degree at most twelve and the distinguished anchor has degree at most ten. -/
theorem retained_anchor_induced_enlargement_59 {G : SimpleGraph (Fin 67)}
    {K A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK59 : K.card = 59) (hA : G.IsIndepSet A)
    (hAK : A ⊆ K) (hA7 : A.card = 7) (huA : u ∈ A)
    (hCenter : ordinaryContacts G K u ≤ 8)
    (hOther : ∀ x ∈ A.erase u, ordinaryContacts G K x ≤ 12) :
    ∃ J : Finset (Fin 67), J ⊆ K ∧ G.IsIndepSet J ∧ J.card = 8 ∧
      u ∈ J ∧ (A \ J).card ≤ 1 := by
  by_contra hNo
  have hDom (x : Fin 67) (hx : x ∈ K \ A) : 0 < ordinaryContacts G A x := by
    by_contra! hZero
    have hMiss (y : Fin 67) (hy : y ∈ A) : ¬ G.Adj x y := by
      intro hxy
      have hPos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
      omega
    have hxOut := (mem_sdiff.mp hx).2
    have hSub : A \ insert x A = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNo ⟨insert x A, insert_subset (mem_sdiff.mp hx).1 hAK,
      indep_insert_of_misses hA hMiss, by rw [card_insert_of_notMem hxOut, hA7],
      mem_insert_of_mem huA, by simp [hSub]⟩
  have hFiber (a : Fin 67) (ha : a ∈ A.erase u) :
      G.IsClique (fiber G A (K \ A) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have haA := mem_of_mem_erase ha
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA haA (fiber_private hx hxOut)
      (fiber_private hy hyOut) hxy hMiss
    change G.IsIndepSet J at hJ
    change J.card = A.card + 1 at hSize
    have hJK : J ⊆ K := insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
      (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hAK))
    have huJ : u ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huA⟩))
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hne
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzA⟩)))
    exact hNo ⟨J, hJK, hJ, by omega,
      huJ, by simpa using card_le_card hLost⟩
  have hInc := induced_incidence_bound hA hAK hDom
  let P := oneContact G A (K \ A)
  have hCenterFiber : (fiber G A (K \ A) u).card ≤ ordinaryContacts G K u := by
    have hSub : fiber G A (K \ A) u ⊆ K.filter (G.Adj u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
    exact card_le_card hSub
  have hOtherFiber : ∀ x ∈ A.erase u, (fiber G A (K \ A) x).card ≤ 2 := by
    intro x hx
    exact fiber_card_le_two hG (hFiber x hx)
  have hPrivate : P.card ≤ 12 + 8 := by
    rw [← sum_fiber_sizes]
    have hErase := sum_le_sum (s := A.erase u) hOtherFiber
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (fun x => (fiber G A (K \ A) x).card) huA
    omega
  have hTotal : (∑ x ∈ A, ordinaryContacts G K x) ≤ 80 := by
    have hErase := sum_le_sum (s := A.erase u) hOther
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (ordinaryContacts G K) huA
    omega
  change 2 * (K.card - A.card) ≤ (∑ x ∈ A, ordinaryContacts G K x) + P.card at hInc
  rw [hK59, hA7] at hInc
  omega


end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A grade-nine center among nine highs has a bare high neighbor with six
low spokes. -/
theorem nine_high_grade_nine_has_six_spoke_peer_of_cap {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {u : Fin 67} (hH9 : H.card = 9) (hGrade : ∀ v, bareDegree G v ≤ 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : 52 ≤ ∑ x ∈ univ \ (univ.filter (Bare G u)),
      min (bareContacts G (univ.filter (Bare G u)) x) 2)
    (hu9 : bareDegree G u = 9) :
    ∃ p ∈ H, Bare G u p ∧ bareContacts G (univ \ H) p = 6 := by
  let B := univ.filter (Bare G u)
  let S := B ∩ H
  have huH : u ∈ H := by
    by_contra hu
    have h := hLow u hu
    omega
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hContact : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB9]
  have hCharge := single_le_sum (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
  rw [hContact] at hCharge
  have hFloorB : 52 ≤ ∑ x ∈ univ \ B, min (bareContacts G B x) 2 := hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  have hRawCap := independent_bare_sum_high_low_cap hLow (I := B) (r := 9)
    (fun v _ => hGrade v)
  have hPart := card_sdiff_add_card_inter B H
  change (∑ v ∈ B, bareDegree G v) ≤ 5 * (B \ H).card + 9 * S.card at hRawCap
  change (B \ H).card + S.card = B.card at hPart
  have hFour : 4 ≤ S.card := by omega
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hB
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hSpokeSum : (∑ v ∈ S, bareContacts G (univ \ H) v) ≤ 6 * S.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := S) (fun v hv => hSpokes v (mem_inter.mp hv).2))
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨huH, huB⟩
  have hMarkedCharge := single_le_sum (f := fun z => bareContacts G (B \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  have hLowContact : bareContacts G (B \ H) u = (B \ H).card := by
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hHigh : (H \ B).card + S.card = 9 := by
    simpa [S, inter_comm B H, hH9] using card_sdiff_add_card_inter H B
  change _ + _ ≤ 5 * (B \ H).card + (∑ v ∈ S, bareContacts G (univ \ H) v) +
    2 * (H \ B).card at hMarked
  by_contra! hNone
  have hEach (v : Fin 67) (hv : v ∈ S) : bareContacts G (univ \ H) v ≤ 5 := by
    have hBound := hSpokes v (mem_inter.mp hv).2
    have hne : bareContacts G (univ \ H) v ≠ 6 := by
      intro heq
      exact hNone v (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2 heq
    omega
  have hSum5 : (∑ v ∈ S, bareContacts G (univ \ H) v) ≤ 5 * S.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := S) hEach)
  omega

theorem nine_high_grade_nine_has_six_spoke_peer {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {u : Fin 67} (hH9 : H.card = 9) (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hu9 : bareDegree G u = 9) :
    ∃ p ∈ H, Bare G u p ∧ bareContacts G (univ \ H) p = 6 :=
  nine_high_grade_nine_has_six_spoke_peer_of_cap hH9
    (fun v => (bare_degree_le_independence_number G v).trans_eq hAlpha) hLow hSpokes
    (hFloor _ (bareNeighbors_independent G univ u) hu9) hu9

end Erdos151.Order67


namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- The grade-nine induced-row upper ledger: a seven-low-plus-center row
whose marked high has five low contacts and whose center-nonneighbor highs
all meet the row has at most 88 internal contacts. -/
theorem nine_high_induced_row_contacts_upper
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p : Fin 67}
    (hH9 : H.card = 9) (huH : u ∈ H) (hpH : p ∈ H) (hup : G.Adj u p)
    (hDegree : ∀ v, G.degree v ≤ 13)
    (hJ8 : J.card = 8) (huJ : u ∈ J)
    (hJL : J ⊆ (univ \ H) ∪ {u})
    (hP : 5 ≤ ordinaryContacts G (J.erase u) p)
    (hMeet : ∀ v ∈ H.erase u, ¬ G.Adj u v → 0 < ordinaryContacts G J v) :
    (∑ x ∈ J, ordinaryContacts G ((univ \ H) ∪ {u}) x) ≤ 78 + G.degree u := by
  let D := H.erase u
  let K := (univ \ H) ∪ {u}
  let W := J.erase u
  let E := D.filter fun v => ¬ G.Adj u v
  have hD8 : D.card = 8 := by simp [D, card_erase_of_mem huH, hH9]
  have hW7 : W.card = 7 := by simp [W, card_erase_of_mem huJ, hJ8]
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.ne.symm, hpH⟩
  have hpE : p ∉ E := by simp [E, hup]
  have hCenterSplit : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
    have hKD : K = univ \ D := by
      ext x
      simp [K, D] <;> tauto
    rw [hKD]
    exact ordinary_degree_high_low_partition G D u
  have hOther (v : Fin 67) (hv : v ∈ E) : 1 ≤ ordinaryContacts G W v := by
    have hvD := (mem_filter.mp hv).1
    have hMiss := (mem_filter.mp hv).2
    obtain ⟨x, hx⟩ := card_pos.mp (hMeet v hvD hMiss)
    obtain ⟨hxJ, hvx⟩ := mem_filter.mp hx
    have hxu : x ≠ u := fun h => hMiss (h ▸ hvx.symm)
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, hxJ⟩, hvx⟩⟩
  have hContactLower : 5 + E.card ≤ ∑ v ∈ D, ordinaryContacts G W v := by
    have hE : E ⊆ D := filter_subset _ _
    have hY : insert p E ⊆ D := insert_subset hpD hE
    have hP' : 5 ≤ ordinaryContacts G W p := hP
    have hSumE : E.card ≤ ∑ v ∈ E, ordinaryContacts G W v := by
      simpa using (sum_le_sum (s := E) hOther)
    have hMonotone := sum_le_sum_of_subset_of_nonneg hY
      (f := ordinaryContacts G W) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hpE] at hMonotone
    omega
  have hCross : (∑ x ∈ W, ordinaryContacts G D x) = ∑ v ∈ D, ordinaryContacts G W v := by
    calc
      _ = ∑ x ∈ W, (D.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ D, (W.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (W.bipartiteBelow G.Adj v).card = (W.filter (G.Adj v)).card
        congr 1
        ext x
        simp [G.adj_comm v x]
  have hWTotal : (∑ x ∈ W, G.degree x) ≤ 91 := by
    have h := sum_le_sum (s := W) (fun x _ => hDegree x)
    simpa [hW7] using h
  have hWPart : (∑ x ∈ W, ordinaryContacts G K x) +
      (∑ x ∈ W, ordinaryContacts G D x) = ∑ x ∈ W, G.degree x := by
    have hKD : K = univ \ D := by
      ext x
      simp [K, D] <;> tauto
    rw [hKD, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  have hEPart := card_filter_add_card_filter_not (s := D) (G.Adj u)
  change (D.filter (G.Adj u)).card + E.card = D.card at hEPart
  rw [hD8] at hEPart
  change ordinaryContacts G D u + E.card = 8 at hEPart
  have hSum := sum_erase_add J (ordinaryContacts G K) huJ
  change (∑ x ∈ W, ordinaryContacts G K x) + ordinaryContacts G K u =
    ∑ x ∈ J, ordinaryContacts G K x at hSum
  rw [hCross] at hWPart
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 78 + G.degree u
  omega


end Erdos151.Order67

#print axioms Erdos151.Order67.retained_anchor_induced_enlargement_59
#print axioms Erdos151.Order67.nine_high_grade_nine_has_six_spoke_peer
#print axioms Erdos151.Order67.nine_high_induced_row_contacts_upper

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- The 59-vertex induced rank-eight ledger saturates all seven noncenter
private fibers and leaves at most thirteen contacts to excluded vertices. -/
theorem induced_eight_59_pure_anchor_ledger
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK59 : K.card = 59) (hKComp : K = univ \ D)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8) (huJ : u ∈ J)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hLink : G.IsIndepSet (K.filter (G.Adj u) : Finset (Fin 67)))
    (hInternal : (∑ x ∈ J, ordinaryContacts G K x) ≤ 87)
    (hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 100) :
    (fiber G J (K \ J) u).card = 1 ∧
      (∀ a ∈ J.erase u, (fiber G J (K \ J) a).card = 2) ∧
      (∑ v ∈ D, ordinaryContacts G J v) ≤ 13 := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hInc := induced_incidence_bound hJ hJK hDom
  have hCenter : (fiber G J (K \ J) u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hxK : x ∈ K.filter (G.Adj u) :=
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
    have hyK : y ∈ K.filter (G.Adj u) :=
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1, (fiber_contact hy).2.symm⟩
    exact hLink hxK hyK hne (hFib u huJ hx hy hne)
  have hOther (a : Fin 67) (ha : a ∈ J.erase u) : (fiber G J (K \ J) a).card ≤ 2 :=
    fiber_card_le_two hG (hFib a (mem_of_mem_erase ha))
  have hOtherSum := sum_le_sum (s := J.erase u) hOther
  simp only [sum_const, smul_eq_mul] at hOtherSum
  rw [card_erase_of_mem huJ, hJ8] at hOtherSum
  have hSplitFiber := sum_erase_add J (fun a => (fiber G J (K \ J) a).card) huJ
  rw [sum_fiber_sizes] at hSplitFiber
  have hOne : (fiber G J (K \ J) u).card = 1 := by rw [hK59, hJ8] at hInc; omega
  have hOtherEq : (∑ a ∈ J.erase u, (fiber G J (K \ J) a).card) =
      ∑ _a ∈ J.erase u, (2 : Nat) := by
    simp only [sum_const, smul_eq_mul, card_erase_of_mem huJ, hJ8]
    omega
  have hEach := (sum_eq_sum_iff_of_le hOther).mp hOtherEq
  have hCross : (∑ x ∈ J, ordinaryContacts G D x) = ∑ v ∈ D, ordinaryContacts G J v := by
    calc
      _ = ∑ x ∈ J, (D.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ D, (J.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (J.bipartiteBelow G.Adj v).card = (J.filter (G.Adj v)).card
        congr 1
        ext x
        simp [G.adj_comm v x]
  have hSplit : (∑ x ∈ J, ordinaryContacts G K x) + (∑ x ∈ J, ordinaryContacts G D x) =
      ∑ x ∈ J, G.degree x := by
    rw [hKComp, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  rw [hCross] at hSplit
  have hInternalLower : 87 ≤ ∑ x ∈ J, ordinaryContacts G K x := by rw [hK59, hJ8] at hInc; omega
  exact ⟨hOne, fun a ha => hEach a ha, by omega⟩

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- Saturated low fibers and two valid singleton rotations give an independent
fourteen-set when eight excluded highs use at most thirteen contacts. -/
theorem induced_eight_59_singleton_rotation_impossible_of_indep_le_thirteen
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {u p : Fin 67}
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum ≤ 13)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8) (huJ : u ∈ J)
    (hDis : Disjoint D K) (hD8 : D.card = 8)
    (hCenter : (fiber G J (K \ J) u).card = 1)
    (hFull : ∀ a ∈ J.erase u, (fiber G J (K \ J) a).card = 2)
    (hFib : ∀ a ∈ J, G.IsClique (fiber G J (K \ J) a : Set (Fin 67)))
    (hMeet : ∀ v ∈ D, 0 < ordinaryContacts G J v)
    (hTotal : (∑ v ∈ D, ordinaryContacts G J v) ≤ 13)
    (hpD : p ∈ D) (hpSix : 6 ≤ ordinaryContacts G J p)
    (hSeeLow : ∀ a ∈ J.erase u, ∀ v ∈ fiber G J D a,
      ∀ x ∈ fiber G J (K \ J) a, G.Adj v x)
    (hSeeCenter : ∀ v ∈ fiber G J D u, ∀ x ∈ fiber G J (K \ J) u, G.Adj v x) : False := by
  let S := D.erase p
  have hS7 : S.card = 7 := by rw [show S = D.erase p by rfl, card_erase_of_mem hpD, hD8]
  have hEach (v : Fin 67) (hv : v ∈ S) : 1 ≤ ordinaryContacts G J v := hMeet v (mem_of_mem_erase hv)
  have hSumLower := sum_le_sum (s := S) hEach
  simp only [sum_const, smul_eq_mul, hS7, mul_one] at hSumLower
  have hTotalSplit := sum_erase_add D (ordinaryContacts G J) hpD
  have hEqual : (∑ _v ∈ S, (1 : Nat)) = ∑ v ∈ S, ordinaryContacts G J v := by
    simp only [sum_const, smul_eq_mul, hS7, mul_one]
    change (∑ v ∈ S, ordinaryContacts G J v) + ordinaryContacts G J p = _ at hTotalSplit
    omega
  have hSingleton (v : Fin 67) (hv : v ∈ S) : ordinaryContacts G J v = 1 :=
    ((sum_eq_sum_iff_of_le hEach).mp hEqual v hv).symm
  have hFiberCenter (v : Fin 67) (hv : v ∈ S) : v ∈ fiber G J D u := by
    have hvD := mem_of_mem_erase hv
    have hvOne : (J.filter (G.Adj v)).card = 1 := hSingleton v hv
    obtain ⟨a, ha⟩ := card_eq_one.mp hvOne
    have hvFiber : v ∈ fiber G J D a := mem_filter.mpr ⟨hvD, ha⟩
    have haJ := (fiber_contact hvFiber).1
    have hau : a = u := by
      by_contra hau
      have haOther : a ∈ J.erase u := mem_erase.mpr ⟨hau, haJ⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp
        (show 1 < (fiber G J (K \ J) a).card by rw [hFull a haOther]; decide)
      exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
        (hFib a haJ hx hy hxy) (fiber_contact hvFiber).2
        (hSeeLow a haOther v hvFiber x hx) (hSeeLow a haOther v hvFiber y hy)
    simpa [hau] using hvFiber
  obtain ⟨holder, hHolder⟩ := card_eq_one.mp hCenter
  have hHolderMem : holder ∈ fiber G J (K \ J) u := by rw [hHolder]; simp
  have hSInd : G.IsIndepSet S := by
    intro x hx y hy hxy hxyEdge
    exact four_clique_absurd hG (fiber_contact (hFiberCenter x hx)).2.symm
      (fiber_contact (hFiberCenter y hy)).2.symm hxyEdge (fiber_contact hHolderMem).2
      (hSeeCenter x (hFiberCenter x hx) holder hHolderMem).symm
      (hSeeCenter y (hFiberCenter y hy) holder hHolderMem).symm
  let U := J.erase u ∪ S
  have hU : G.IsIndepSet U := by
    intro x hx y hy hxy hxyEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hxyEdge
    · have hyD := mem_of_mem_erase hy
      have hyOut : y ∉ J := fun hyJ => (Finset.disjoint_left.mp hDis) hyD (hJK hyJ)
      exact (fiber_private (hFiberCenter y hy) hyOut).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hxyEdge.symm
    · have hxD := mem_of_mem_erase hx
      have hxOut : x ∉ J := fun hxJ => (Finset.disjoint_left.mp hDis) hxD (hJK hxJ)
      exact (fiber_private (hFiberCenter x hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hxyEdge
    · exact hSInd hx hy hxy hxyEdge
  have hUSplit : Disjoint (J.erase u) S := Finset.disjoint_left.mpr (by
    intro x hxJ hxS
    exact (Finset.disjoint_left.mp hDis) (mem_of_mem_erase hxS) (hJK (mem_of_mem_erase hxJ)))
  have hUSize : U.card = 7 + S.card := by
    dsimp [U]
    rw [card_union_of_disjoint hUSplit, card_erase_of_mem huJ, hJ8]
  have hBound := hU.card_le_indepNum
  omega

open Classical in
theorem induced_eight_59_singleton_rotation_impossible
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {u p : Fin 67}
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 9)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8) (huJ : u ∈ J)
    (hDis : Disjoint D K) (hD8 : D.card = 8)
    (hCenter : (fiber G J (K \ J) u).card = 1)
    (hFull : ∀ a ∈ J.erase u, (fiber G J (K \ J) a).card = 2)
    (hFib : ∀ a ∈ J, G.IsClique (fiber G J (K \ J) a : Set (Fin 67)))
    (hMeet : ∀ v ∈ D, 0 < ordinaryContacts G J v)
    (hTotal : (∑ v ∈ D, ordinaryContacts G J v) ≤ 13)
    (hpD : p ∈ D) (hpSix : 6 ≤ ordinaryContacts G J p)
    (hSeeLow : ∀ a ∈ J.erase u, ∀ v ∈ fiber G J D a,
      ∀ x ∈ fiber G J (K \ J) a, G.Adj v x)
    (hSeeCenter : ∀ v ∈ fiber G J D u, ∀ x ∈ fiber G J (K \ J) u, G.Adj v x) : False :=
  induced_eight_59_singleton_rotation_impossible_of_indep_le_thirteen hG (by omega)
    hJ hJK hJ8 huJ hDis hD8 hCenter hFull hFib hMeet hTotal hpD hpSix hSeeLow hSeeCenter

end Erdos151.Order67


namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- An induced eight retaining five bare contacts at an omitted high meets
every further omitted high in the ordinary graph. -/
theorem induced_eight_meets_omitted_highs_of_five_contacts
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p : Fin 67}
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (huH : u ∈ H) (huJ : u ∈ J) (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hSub : J ⊆ (univ \ H) ∪ {u})
    (hpJ : p ∉ J) (hContact : 5 ≤ bareContacts G J p) :
    ∀ v ∈ H \ J, 0 < ordinaryContacts G J v := by
  intro v hv
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hvx
    have h : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
    omega
  have hvJ := (mem_sdiff.mp hv).2
  have hvp : v ≠ p := by
    intro hvp
    subst v
    have hPos : 0 < (J.filter (Bare G p)).card := by change 0 < bareContacts G J p; omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    exact hMiss x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvJ, hJ8]
  have hpI : p ∉ I := by simp [I, hvp.symm, hpJ]
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hBound : I ∩ H ⊆ {u, v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · simp
      · rcases mem_union.mp (hSub hxJ) with hxLow | hxu
        · exact ((mem_sdiff.mp hxLow).2 hxH).elim
        · have hxEq := mem_singleton.mp hxu
          subst x
          simp
    exact (card_le_card hBound).trans card_le_two
  have hRetained : 5 ≤ bareContacts G I p := by
    have hBound : J.filter (Bare G p) ⊆ I.filter (Bare G p) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have h := card_le_card hBound
    change bareContacts G J p ≤ bareContacts G I p at h
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hBound := hFloor I hI hI9
  have hExcess := single_le_sum (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpI⟩)
  omega


end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- At independence nine, every low independent eight meets every high. -/
theorem independence_nine_low_eight_meets_highs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hAlpha : G.indepNum = 9) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hJ : G.IsIndepSet J) (hJL : J ⊆ univ \ H) (hJ8 : J.card = 8) :
    ∀ v ∈ H, 0 < ordinaryContacts G J v := by
  intro v hv
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hadj
    have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hadj⟩⟩
    omega
  have hvOut : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvOut, hJ8]
  have hWidth : (I ∩ H).card ≤ 1 := by
    have hSub : I ∩ H ⊆ {v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
    simpa using card_le_card hSub
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 9)
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hBound := hFloor I hI hI9
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- At nine highs and independence nine, a high cannot have bare grade nine. -/
theorem nine_highs_bare_degree_le_eight_of_six_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 9)
    (hAlpha : G.indepNum = 9) (hDegree : ∀ x, G.degree x ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) (u : Fin 67) :
    bareDegree G u ≤ 8 := by
  by_contra! hBig
  have hCap := bare_degree_le_independence_number G u
  have hu9 : bareDegree G u = 9 := by omega
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  have hPure := independence_nine_grade_nine_pure hAlpha hu9
  have hU9 : G.degree u = 9 := by rw [pure_vertex_degree_eq_bare_degree hPure, hu9]
  obtain ⟨p, hpH, hup, hSix⟩ := nine_high_grade_nine_has_six_spoke_peer hH hAlpha hLow hSpokes hFloor hu9
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  let L := (univ : Finset (Fin 67)) \ H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hSix
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hpK : p ∉ K := by
    intro hp
    rcases mem_union.mp hp with hpL | hpu'
    · exact (mem_sdiff.mp hpL).2 hpH
    · exact hup.1.ne (mem_singleton.mp hpu').symm
  have hD8 : D.card = 8 := by rw [show D = H.erase u by rfl, card_erase_of_mem huH, hH]
  have hKComp : K = univ \ D := by
    ext x
    simp [K, L, D] <;> tauto
  have hK59 : K.card = 59 := by rw [hKComp]; simp [card_sdiff, hD8]
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := by
    intro hux
    exact hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _)) (hCL.trans subset_union_left)
  have hA7 : A.card = 7 := by simp [A, card_insert_of_notMem huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 8 := by
    have hSub : insert p (K.filter (G.Adj u)) ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset u _).mpr hup.1
      · exact (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2
    have hpOut : p ∉ K.filter (G.Adj u) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree, hU9] at h
    change (K.filter (G.Adj u)).card ≤ 8
    omega
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := by
      have hxA := (mem_erase.mp hx).2
      rcases mem_insert.mp hxA with hxu | hxC
      · exact ((mem_erase.mp hx).1 hxu).elim
      · exact hxC
    have hxp : G.Adj x p := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    have hd := hDegree x
    change (K.filter (G.Adj x)).card ≤ 12
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement_59 hG hK59 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have h := card_sdiff_add_card_inter C J; omega
  have hpJ : p ∉ J := fun hpJ => hpK (hJK hpJ)
  have hContact : 6 ≤ bareContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hpu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have huOut : u ∉ C ∩ J := fun h => huC (mem_inter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem huOut] at h
    change _ ≤ bareContacts G J p at h
    omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    low_plus_one_high_independence_le_eight hAlpha hLow hFloor hT hTK
  have hLink : G.IsIndepSet (K.filter (G.Adj u) : Finset (Fin 67)) := by
    have hSub : K.filter (G.Adj u) ⊆ univ.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, hPure x (mem_filter.mp hx).2⟩
    exact (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hDis : Disjoint D K := Finset.disjoint_left.mpr (by
    intro x hxD hxK
    rw [hKComp] at hxK
    exact (mem_sdiff.mp hxK).2 hxD)
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    have hSub : C ∩ J ⊆ (J.erase u).filter (G.Adj p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), (mem_inter.mp hx).2⟩,
        (mem_filter.mp hxC).2.1⟩
    exact hRetain.trans (card_le_card hSub)
  have hMeet (v : Fin 67) (hv : v ∈ H.erase u) (_ : ¬ G.Adj u v) :
      0 < ordinaryContacts G J v := by
    have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hv (hJK hvJ)
    exact induced_eight_meets_omitted_highs_of_five_contacts hAlpha hLow hFloor
      huH huJ hJ hJ8 hJK hpJ (by omega) v (mem_sdiff.mpr ⟨mem_of_mem_erase hv, hvJ⟩)
  have hInternal := nine_high_induced_row_contacts_upper hH huH hpH hup.1 hDegree hJ8 huJ hJK hP hMeet
  rw [hU9] at hInternal
  have hInternal87 : (∑ x ∈ J, ordinaryContacts G K x) ≤ 87 := by change _ ≤ 78 + 9 at hInternal; omega
  have hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 100 := by
    have hErase := sum_le_sum (s := J.erase u) (fun x _ => hDegree x)
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => G.degree x) huJ
    omega
  obtain ⟨hCenterFiber, hFull, hTotal⟩ := induced_eight_59_pure_anchor_ledger hG hK59 hKComp
    hJ hJK hJ8 huJ hMax hLink hInternal87 hDegreeSum
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨_, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hpH⟩
  have hpSix : 6 ≤ ordinaryContacts G J p := by
    have hSub : J.filter (Bare G p) ⊆ J.filter (G.Adj p) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    have h := card_le_card hSub
    change bareContacts G J p ≤ ordinaryContacts G J p at h
    omega
  have hMeetD (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G J v := by
    have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hv (hJK hvJ)
    exact induced_eight_meets_omitted_highs_of_five_contacts hAlpha hLow hFloor
      huH huJ hJ hJ8 hJK hpJ (by omega) v (mem_sdiff.mpr ⟨mem_of_mem_erase hv, hvJ⟩)
  have hSeeLow (a : Fin 67) (ha : a ∈ J.erase u) (v : Fin 67) (hv : v ∈ fiber G J D a)
      (x : Fin 67) (hx : x ∈ fiber G J (K \ J) a) : G.Adj v x := by
    have haJ := mem_of_mem_erase ha
    have hxK := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    let T := insert x (J.erase a)
    obtain ⟨hT, hSize⟩ := swap_one hJ haJ (fiber_private hx hxOut)
    have hTK : T ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
    have hT8 : T.card = 8 := hSize.trans hJ8
    have huT : u ∈ T := mem_insert_of_mem (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huJ⟩)
    have hRetainT : 4 ≤ (C ∩ T).card := by
      have hSub : (C ∩ J).erase a ⊆ C ∩ T := by
        intro y hy
        have hyCJ := mem_of_mem_erase hy
        exact mem_inter.mpr ⟨(mem_inter.mp hyCJ).1,
          mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_erase hy, (mem_inter.mp hyCJ).2⟩)⟩
      have h := card_le_card hSub
      by_cases haCJ : a ∈ C ∩ J
      · rw [card_erase_of_mem haCJ] at h
        omega
      · simp [erase_eq_of_notMem haCJ] at h
        omega
    have hPContact : 5 ≤ bareContacts G T p := by
      have hSub : insert u (C ∩ T) ⊆ T.filter (Bare G p) := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨huT, hpu⟩
        · exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).2⟩
      have huOut : u ∉ C ∩ T := fun h => huC (mem_inter.mp h).1
      have h := card_le_card hSub
      rw [card_insert_of_notMem huOut] at h
      change _ ≤ bareContacts G T p at h
      omega
    have hvD := (mem_filter.mp hv).1
    have hvT : v ∉ T := fun hvT => (Finset.disjoint_left.mp hDis) hvD (hTK hvT)
    have hpT : p ∉ T := fun hpT => hpK (hTK hpT)
    have hMeet := induced_eight_meets_omitted_highs_of_five_contacts hAlpha hLow hFloor
      huH huT hT hT8 hTK hpT hPContact v (mem_sdiff.mpr ⟨mem_of_mem_erase hvD, hvT⟩)
    obtain ⟨y, hy⟩ := card_pos.mp hMeet
    obtain ⟨hyT, hvy⟩ := mem_filter.mp hy
    rcases mem_insert.mp hyT with rfl | hyJ
    · exact hvy
    · have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hvD (hJK hvJ)
      exact ((fiber_private hv hvJ).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim
  have hSeeCenter (v : Fin 67) (hv : v ∈ fiber G J D u)
      (x : Fin 67) (hx : x ∈ fiber G J (K \ J) u) : G.Adj v x := by
    have hxK := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    let T := insert x (J.erase u)
    obtain ⟨hT, hSize⟩ := swap_one hJ huJ (fiber_private hx hxOut)
    have hxNe : x ≠ u := fun h => hxOut (h ▸ huJ)
    have hxL : x ∈ L := by
      rcases mem_union.mp hxK with hxL | hxu
      · exact hxL
      · exact (hxNe (mem_singleton.mp hxu)).elim
    have hJL : J.erase u ⊆ L := by
      intro y hy
      rcases mem_union.mp (hJK (mem_of_mem_erase hy)) with hyL | hyu
      · exact hyL
      · exact ((ne_of_mem_erase hy) (mem_singleton.mp hyu)).elim
    have hTL : T ⊆ L := insert_subset hxL hJL
    have hT8 : T.card = 8 := hSize.trans hJ8
    have hvD := (mem_filter.mp hv).1
    have hMeet := independence_nine_low_eight_meets_highs hAlpha hLow hFloor hT hTL hT8
      v (mem_of_mem_erase hvD)
    obtain ⟨y, hy⟩ := card_pos.mp hMeet
    obtain ⟨hyT, hvy⟩ := mem_filter.mp hy
    rcases mem_insert.mp hyT with rfl | hyJ
    · exact hvy
    · have hvJ : v ∉ J := fun hvJ => (Finset.disjoint_left.mp hDis) hvD (hJK hvJ)
      exact ((fiber_private hv hvJ).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim
  exact induced_eight_59_singleton_rotation_impossible hG hAlpha hJ hJK hJ8 huJ hDis hD8
    hCenterFiber hFull hFib hMeetD hTotal hpD hpSix hSeeLow hSeeCenter

end Erdos151.Order67

#print axioms Erdos151.Order67.nine_highs_bare_degree_le_eight_of_six_low_spokes

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- In the nine-high grade-eight induced row, private and singleton
counts satisfy q+s≤19. -/
theorem induced_eight_59_private_singleton_cap_of_no_triple_replacement
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)}
    (hG : G.CliqueFree 4)
    (hNoThree : ∀ a ∈ J, ∀ T ⊆ D, T.card = 3 → G.IsIndepSet (J.erase a ∪ T : Finset (Fin 67)) → False)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hDis : Disjoint D K)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hMeet : ∀ T ⊆ K, G.IsIndepSet T → T.card = 8 →
      ∀ v ∈ D, 0 < ordinaryContacts G T v)
    (hQ : 14 ≤ (oneContact G J (K \ J)).card) :
    (oneContact G J (K \ J)).card + (oneContact G J D).card ≤ 19 := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨_, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  let P := fun a => fiber G J (K \ J) a
  let Q := fun a => fiber G J D a
  let E := J.filter fun a => (P a).card = 0
  have hP (a : Fin 67) (ha : a ∈ J) : (P a).card ≤ 2 := fiber_card_le_two hG (hFib a ha)
  have hSeen (a v x : Fin 67) (ha : a ∈ J) (hv : v ∈ Q a) (hx : x ∈ P a) : G.Adj v x := by
    have hvD := (mem_filter.mp hv).1
    have hvJ : v ∉ J := fun h => (Finset.disjoint_left.mp hDis) hvD (hJK h)
    exact induced_eight_singleton_high_sees_holder hJ hJK hJ8 ha hv hvJ hx
      (fun T hTK hT hT8 => hMeet T hTK hT hT8 v hvD)
  have hQSmall (a : Fin 67) (ha : a ∈ J) :
      ∀ T ⊆ Q a, G.IsIndepSet T → T.card ≤ 2 := by
    intro T hTQ hT
    by_contra! hLarge
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hRQ := hRT.trans hTQ
    have hR := hT.mono (coe_subset.mpr hRT)
    let U := J.erase a ∪ R
    have hU : G.IsIndepSet U := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
      · have hyQ := hRQ hy
        have hyOut : y ∉ J := fun hyJ => (Finset.disjoint_left.mp hDis) (mem_filter.mp hyQ).1 (hJK hyJ)
        exact (fiber_private hyQ hyOut).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
      · have hxQ := hRQ hx
        have hxOut : x ∉ J := fun hxJ => (Finset.disjoint_left.mp hDis) (mem_filter.mp hxQ).1 (hJK hxJ)
        exact (fiber_private hxQ hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
      · exact hR hx hy hxy hEdge
    exact hNoThree a ha R (fun x hx => (mem_filter.mp (hRQ hx)).1) hR3 hU
  have hQTri (a : Fin 67) (ha : a ∈ J) : G.CliqueFreeOn (Q a : Set (Fin 67)) 3 := by
    intro T hTQ hTri
    exact hG _ (hTri.insert (a := a) fun x hx => (fiber_contact (hTQ hx)).2.symm)
  have hQ5 (a : Fin 67) (ha : a ∈ J) : (Q a).card ≤ 5 :=
    triangleFree_independentTwo_card_le_five (hQTri a ha) (hQSmall a ha)
  have hQInd (a : Fin 67) (ha : a ∈ J) (hPositive : 0 < (P a).card) : G.IsIndepSet (Q a) := by
    obtain ⟨holder, hHolder⟩ := card_pos.mp hPositive
    intro x hx y hy hxy hEdge
    exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      hEdge (fiber_contact hHolder).2 (hSeen a x holder ha hx hHolder).symm
      (hSeen a y holder ha hy hHolder).symm
  have hQZero (a : Fin 67) (ha : a ∈ J) (hTwo : (P a).card = 2) : (Q a).card = 0 := by
    by_contra! hPositive
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hPositive)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (P a).card by omega)
    exact four_clique_absurd hG (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      (hFib a ha hx hy hxy) (fiber_contact hv).2 (hSeen a v x ha hv hx) (hSeen a v y ha hv hy)
  have hWeighted (a : Fin 67) (ha : a ∈ J) :
      2 * (P a).card + (Q a).card ≤ 4 + (if (P a).card = 0 then 1 else 0) := by
    have hPCap := hP a ha
    by_cases hZero : (P a).card = 0
    · have h := hQ5 a ha
      simp [hZero]
      omega
    · have hPos : 0 < (P a).card := Nat.pos_of_ne_zero hZero
      by_cases hTwo : (P a).card = 2
      · have h := hQZero a ha hTwo
        simp [hZero]
        omega
      · have hQI := hQInd a ha hPos
        have h := hQSmall a ha (Q a) Subset.rfl hQI
        simp [hZero]
        omega
  have hEmptyCost (a : Fin 67) (ha : a ∈ J) :
      (P a).card + 2 * (if (P a).card = 0 then 1 else 0) ≤ 2 := by
    have h := hP a ha
    by_cases hz : (P a).card = 0 <;> simp [hz] <;> omega
  have hWeightedSum := sum_le_sum (s := J) hWeighted
  have hEmptySum := sum_le_sum (s := J) hEmptyCost
  have hECount : (∑ a ∈ J, if (P a).card = 0 then 1 else 0) = E.card := by
    rw [← sum_filter]
    simp [E]
  simp only [sum_add_distrib, ← mul_sum] at hWeightedSum hEmptySum
  rw [sum_fiber_sizes G J (K \ J), sum_fiber_sizes G J D, hECount] at hWeightedSum
  rw [sum_fiber_sizes G J (K \ J), hECount] at hEmptySum
  simp only [sum_const, smul_eq_mul, hJ8] at hWeightedSum hEmptySum
  omega

open Classical in
theorem induced_eight_59_private_singleton_cap
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 9)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hDis : Disjoint D K)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hMeet : ∀ T ⊆ K, G.IsIndepSet T → T.card = 8 →
      ∀ v ∈ D, 0 < ordinaryContacts G T v)
    (hQ : 14 ≤ (oneContact G J (K \ J)).card) :
    (oneContact G J (K \ J)).card + (oneContact G J D).card ≤ 19 := by
  refine induced_eight_59_private_singleton_cap_of_no_triple_replacement hG ?_
    hJ hJK hJ8 hDis hMax hMeet hQ
  intro a ha T hTD hT3 hT
  have hDT : Disjoint (J.erase a) T := disjoint_left.mpr fun _ hx hy =>
    (disjoint_left.mp hDis) (hTD hy) (hJK (mem_of_mem_erase hx))
  have hSize : (J.erase a ∪ T).card = 10 := by
    rw [card_union_of_disjoint hDT, card_erase_of_mem ha, hJ8, hT3]
  have hBound := hT.card_le_indepNum
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- The grade-eight 59-vertex rank-eight ledger gives q≥14 and bounds
excluded-high contacts by q−1. -/
theorem induced_eight_59_private_contact_ledger
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hK59 : K.card = 59) (hKComp : K = univ \ D)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hInternal : (∑ x ∈ J, ordinaryContacts G K x) ≤ 88)
    (hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 101) :
    14 ≤ (oneContact G J (K \ J)).card ∧
      (∑ v ∈ D, ordinaryContacts G J v) + 1 ≤ (oneContact G J (K \ J)).card := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hSize, _⟩
    have h := hMax T hTK hT
    omega
  obtain ⟨hDom, _⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hInc := induced_incidence_bound hJ hJK hDom
  have hCross : (∑ x ∈ J, ordinaryContacts G D x) = ∑ v ∈ D, ordinaryContacts G J v := by
    calc
      _ = ∑ x ∈ J, (D.bipartiteAbove G.Adj x).card := by simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ D, (J.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (J.bipartiteBelow G.Adj v).card = (J.filter (G.Adj v)).card
        congr 1
        ext x
        simp [G.adj_comm v x]
  have hSplit : (∑ x ∈ J, ordinaryContacts G K x) + (∑ x ∈ J, ordinaryContacts G D x) =
      ∑ x ∈ J, G.degree x := by
    rw [hKComp, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  rw [hCross] at hSplit
  rw [hK59, hJ8] at hInc
  exact ⟨by omega, by omega⟩

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- The grade-eight private and high-contact ledgers are incompatible once
one excluded high has six contacts. -/
theorem induced_eight_59_private_singleton_conflict_of_cap
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {p : Fin 67}
    (hD8 : D.card = 8) (hMeet : ∀ v ∈ D, 0 < ordinaryContacts G J v)
    (hCap : (oneContact G J (K \ J)).card + (oneContact G J D).card ≤ 19)
    (hTotal : (∑ v ∈ D, ordinaryContacts G J v) + 1 ≤ (oneContact G J (K \ J)).card)
    (hpD : p ∈ D) (hpSix : 6 ≤ ordinaryContacts G J p) : False := by
  let S := oneContact G J D
  change (oneContact G J (K \ J)).card + S.card ≤ 19 at hCap
  have hEach (v : Fin 67) (hv : v ∈ D.erase p) :
      2 ≤ ordinaryContacts G J v + (if ordinaryContacts G J v = 1 then 1 else 0) := by
    have hPositive := hMeet v (mem_of_mem_erase hv)
    split <;> omega
  have hOthers := sum_le_sum (s := D.erase p) hEach
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hOthers
  have hFiltered : (D.erase p).filter (fun v => ordinaryContacts G J v = 1) = S := by
    ext v
    simp only [S, oneContact, mem_filter, mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hvD, hvOne⟩
      exact ⟨⟨fun h => by subst v; omega, hvD⟩, hvOne⟩
  rw [card_erase_of_mem hpD, hD8, hFiltered] at hOthers
  have hTotalSplit := sum_erase_add D (ordinaryContacts G J) hpD
  omega

open Classical in
theorem induced_eight_59_private_singleton_conflict
    {G : SimpleGraph (Fin 67)} {K J D : Finset (Fin 67)} {p : Fin 67}
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 9)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hDis : Disjoint D K) (hD8 : D.card = 8)
    (hMax : ∀ T ⊆ K, G.IsIndepSet T → T.card ≤ 8)
    (hMeet : ∀ T ⊆ K, G.IsIndepSet T → T.card = 8 →
      ∀ v ∈ D, 0 < ordinaryContacts G T v)
    (hQ : 14 ≤ (oneContact G J (K \ J)).card)
    (hTotal : (∑ v ∈ D, ordinaryContacts G J v) + 1 ≤ (oneContact G J (K \ J)).card)
    (hpD : p ∈ D) (hpSix : 6 ≤ ordinaryContacts G J p) : False := by
  have hCap := induced_eight_59_private_singleton_cap hG hAlpha hJ hJK hJ8 hDis hMax hMeet hQ
  exact induced_eight_59_private_singleton_conflict_of_cap hD8 (hMeet J hJK hJ hJ8) hCap hTotal hpD hpSix

end Erdos151.Order67


namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
/-- A grade-eight high cannot be bare to a high with six low spokes. -/
theorem nine_high_grade_eight_center_avoids_six_spoke_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (hG : G.CliqueFree 4) (hH9 : H.card = 9) (hAlpha : G.indepNum = 9)
    (hDegree : ∀ v, G.degree v ≤ 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v, bareDegree G v ≤ 8)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (huH : u ∈ H) (hpH : p ∈ H) (hu8 : bareDegree G u = 8)
    (hup : Bare G u p) (hpSpokes : bareContacts G (univ \ H) p = 6) : False := by
  have hUDegree := independence_nine_grade_eight_degree_le_ten hG hAlpha hu8
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  let L := (univ : Finset (Fin 67)) \ H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hpSpokes
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 huH
  have hpK : p ∉ K := by
    intro hp
    rcases mem_union.mp hp with hpL | hpu'
    · exact (mem_sdiff.mp hpL).2 hpH
    · exact hup.1.ne (mem_singleton.mp hpu').symm
  have hD8 : D.card = 8 := by rw [show D = H.erase u by rfl, card_erase_of_mem huH, hH9]
  have hKComp : K = univ \ D := by
    ext x
    simp [K, L, D] <;> tauto
  have hK59 : K.card = 59 := by rw [hKComp]; simp [card_sdiff, hD8]
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := by
    intro hux
    exact hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _))
    (hCL.trans (subset_union_left))
  have hA7 : A.card = 7 := by simp [A, card_insert_of_notMem huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 8 := by
    have hSpokeU := hSpokes u huH
    have hBareSplit := eight_high_total_bare_degree_eq_low_add_high (G := G) H u
    have hBareHigh : 2 ≤ bareContacts G H u := by omega
    have hBareSub : H.filter (Bare G u) ⊆ D.filter (G.Adj u) := by
      intro x hx
      obtain ⟨hxH, hux⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hux.1.ne.symm, hxH⟩, hux.1⟩
    have h := card_le_card hBareSub
    change bareContacts G H u ≤ ordinaryContacts G D u at h
    have hSplit : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
      rw [hKComp]
      exact ordinary_degree_high_low_partition G D u
    omega
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := by
      have hxA := (mem_erase.mp hx).2
      rcases mem_insert.mp hxA with hxu | hxC
      · exact ((mem_erase.mp hx).1 hxu).elim
      · exact hxC
    have hxp : G.Adj x p := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    have hd := hDegree x
    change (K.filter (G.Adj x)).card ≤ 12
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement_59 hG hK59 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have h := card_sdiff_add_card_inter C J; omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    low_plus_one_high_independence_le_eight hAlpha hLow hFloor hT hTK
  have hDis : Disjoint D K := Finset.disjoint_left.mpr (by
    intro x hxD hxK
    rw [hKComp] at hxK
    exact (mem_sdiff.mp hxK).2 hxD)
  have hAllMeet (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) (hT8 : T.card = 8)
      (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G T v := by
    have hvT : v ∉ T := fun h => (Finset.disjoint_left.mp hDis) hv (hTK h)
    exact grade_eight_induced_eight_meets_omitted_highs hLow hGrade hFloor hT hT8 hTK
      v (mem_sdiff.mpr ⟨mem_of_mem_erase hv, hvT⟩)
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    have hSub : C ∩ J ⊆ (J.erase u).filter (G.Adj p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), (mem_inter.mp hx).2⟩,
        (mem_filter.mp hxC).2.1⟩
    exact hRetain.trans (card_le_card hSub)
  have hMeet (v : Fin 67) (hv : v ∈ H.erase u) (_ : ¬ G.Adj u v) :
      0 < ordinaryContacts G J v := hAllMeet J hJK hJ hJ8 v hv
  have hInternal := nine_high_induced_row_contacts_upper hH9 huH hpH hup.1 hDegree hJ8 huJ hJK hP hMeet
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 78 + G.degree u at hInternal
  have hInternal88 : (∑ x ∈ J, ordinaryContacts G K x) ≤ 88 := by omega
  have hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 101 := by
    have hErase := sum_le_sum (s := J.erase u) (fun x _ => hDegree x)
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => G.degree x) huJ
    omega
  obtain ⟨hQ, hTotal⟩ := induced_eight_59_private_contact_ledger hJ hJK hJ8 hK59 hKComp hMax
    hInternal88 hDegreeSum
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hpH⟩
  have hpSix : 6 ≤ ordinaryContacts G J p := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (G.Adj p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hup.1.symm⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2.1⟩
    have huOut : u ∉ C ∩ J := fun h => huC (mem_inter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem huOut] at h
    change _ ≤ ordinaryContacts G J p at h
    omega
  exact induced_eight_59_private_singleton_conflict hG hAlpha hJ hJK hJ8 hDis hD8 hMax hAllMeet
    hQ hTotal hpD hpSix


end Erdos151.Order67

#print axioms Erdos151.Order67.induced_eight_59_private_singleton_cap
#print axioms Erdos151.Order67.induced_eight_59_private_contact_ledger
#print axioms Erdos151.Order67.induced_eight_59_private_singleton_conflict
#print axioms Erdos151.Order67.nine_high_grade_eight_center_avoids_six_spoke_high

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A grade-eight center has a maximum-nine successor retaining seven bare
neighbors, using exactly four highs, all of grade eight. -/
theorem nine_high_grade_eight_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hH : H.card = 9) (hAlpha : G.indepNum = 9)
    (hDegree : ∀ x, G.degree x ≤ 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (hu8 : bareDegree G u = 8) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧
      7 ≤ bareContacts G I u ∧ (I ∩ H).card = 4 ∧
        ∀ x ∈ I ∩ H, bareDegree G x = 8 := by
  have hGrade := nine_highs_bare_degree_le_eight_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  let B := univ.filter (Bare G u)
  have hB8 : B.card = 8 := hu8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun hu => G.irrefl (mem_filter.mp hu).2.1
  have hBContact : bareContacts G B u = 8 := by
    change (B.filter (Bare G u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB8]
  have hBNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hB hLocal (empty_subset _)
      (by simp) (fun x _ => hDegree x)
    simp only [card_empty, add_zero] at hBudget
    rw [hBContact] at hCharge
    omega
  obtain ⟨I, hI, hIOrder, hLost⟩ := exists_ordinary_enlargement hB hBNot
  have hI9 : I.card = 9 := by omega
  have hRetained : 7 ≤ bareContacts G I u := by
    have hSub : B ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    have hp := card_sdiff_add_card_inter B I
    change 7 ≤ (I.filter (Bare G u)).card
    omega
  have huI : u ∉ I := by
    intro huI
    have hPos : 0 < (I.filter (Bare G u)).card := by change 0 < bareContacts G I u; omega
    obtain ⟨x, hx⟩ := card_pos.mp hPos
    exact hI huI (mem_filter.mp hx).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
  let S := I ∩ H
  let F := S.filter (Bare G u)
  let q := bareContacts G (I \ H) u
  have hPart : (I \ H).card + S.card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have hHighPart : (H \ I).card + S.card = 9 := by
    simpa [S, inter_comm I H, hH] using card_sdiff_add_card_inter H I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap (I := I) hLow (r := 8) (fun x _ => hGrade x)
  change _ ≤ 5 * (I \ H).card + 8 * S.card at hCap
  have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, huI⟩
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2) (fun _ _ => Nat.zero_le _) huOut
  have hFloorI := hFloor I hI hI9
  have hRank : 4 ≤ S.card := by omega
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) + F.card ≤ 6 * S.card := by
    have hAt (x : Fin 67) (hx : x ∈ S) :
        bareContacts G (univ \ H) x + (if x ∈ F then 1 else 0) ≤ 6 := by
      have hxH := (mem_inter.mp hx).2
      have hBound := hSpokes x hxH
      by_cases hxF : x ∈ F
      · have hux : Bare G u x := (mem_filter.mp hxF).2
        have hLess : bareContacts G (univ \ H) x ≠ 6 := by
          intro hSix
          exact nine_high_grade_eight_center_avoids_six_spoke_high hG hH hAlpha hDegree hLow hGrade hSpokes hFloor
            huH hxH hu8 hux hSix
        simp [hxF]
        omega
      · simp [hxF]
        omega
    have hSum := sum_le_sum (s := S) hAt
    simp only [sum_add_distrib] at hSum
    have hFCount : (∑ x ∈ S, if x ∈ F then 1 else 0) = F.card := by
      rw [← sum_filter]
      have hEq : S.filter (fun x => x ∈ F) = F := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hEq]
      simp
    rw [hFCount] at hSum
    simpa [Nat.mul_comm] using hSum
  have hPartition : q + F.card = bareContacts G I u := by
    have h := bareContacts_partition (I := I) (H := H) (G := G) u
    change q + F.card = bareContacts G I u at h
    exact h
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hLowCharge := single_le_sum (f := fun v => bareContacts G (I \ H) v)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH, huI⟩)
  change _ + _ ≤ 5 * (I \ H).card + (∑ x ∈ S, bareContacts G (univ \ H) x) +
    2 * (H \ I).card at hMarked
  change q ≤ _ at hLowCharge
  have hWidth : S.card = 4 := by omega
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2))
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := S) (fun x _ => hGrade x))
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hSumEq : (∑ x ∈ S, bareDegree G x) = ∑ _x ∈ S, (8 : Nat) := by
    simp only [sum_const, smul_eq_mul, hWidth]
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun x hx => hGrade x)).mp hSumEq
  exact ⟨I, hI, hI9, huI, hRetained, hWidth, fun x hx => hEach x hx⟩

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Every grade-eight high has at most five low spokes. -/
theorem nine_high_grade_eight_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hH : H.card = 9) (hAlpha : G.indepNum = 9)
    (hDegree : ∀ x, G.degree x ≤ 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (huH : u ∈ H) (hu8 : bareDegree G u = 8) : bareContacts G (univ \ H) u ≤ 5 := by
  by_contra! hBig
  have hu6 : bareContacts G (univ \ H) u = 6 := by have := hSpokes u huH; omega
  obtain ⟨I, hI, hI9, huI, hRetained, hWidth, hEach⟩ :=
    nine_high_grade_eight_successor hG hH hAlpha hDegree hLow hSpokes hFloor hu8
  have hEmpty : (I ∩ H).filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxIH := (mem_filter.mp hx).1
    have hux := (mem_filter.mp hx).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hzx, hzu⟩ => hux.2 ⟨z, hzu, hzx⟩⟩
    exact nine_high_grade_eight_center_avoids_six_spoke_high hG hH hAlpha hDegree hLow
      (nine_highs_bare_degree_le_eight_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor)
      hSpokes hFloor (mem_inter.mp hxIH).2 huH (hEach x hxIH) hxu hu6
  have hHigh : bareContacts G (I ∩ H) u = 0 := by
    change ((I ∩ H).filter (Bare G u)).card = 0
    simp [hEmpty]
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  have hLowCap : bareContacts G (I \ H) u ≤ bareContacts G (univ \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxIH, hux⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxIH).2⟩, hux⟩
  omega

open Classical in
/-- Once all grade-eight highs have at most five spokes, the successor
bound sharpens each grade-eight center to at most four spokes. -/
theorem nine_high_grade_eight_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hH : H.card = 9) (hAlpha : G.indepNum = 9)
    (hDegree : ∀ x, G.degree x ≤ 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (huH : u ∈ H) (hu8 : bareDegree G u = 8) : bareContacts G (univ \ H) u ≤ 4 := by
  obtain ⟨I, hI, hI9, huI, hRetained, hWidth, hEach⟩ :=
    nine_high_grade_eight_successor hG hH hAlpha hDegree hLow hSpokes hFloor hu8
  let S := I ∩ H
  let q := bareContacts G (I \ H) u
  have hPart : (I \ H).card + S.card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have hHighPart : (H \ I).card + S.card = 9 := by
    simpa [S, inter_comm I H, hH] using card_sdiff_add_card_inter H I
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) ≤ 5 * S.card := by
    have h := sum_le_sum (s := S) (fun x hx =>
      nine_high_grade_eight_spokes_le_five hG hH hAlpha hDegree hLow hSpokes hFloor (mem_inter.mp hx).2 (hEach x hx))
    simpa [Nat.mul_comm] using h
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hCharge := single_le_sum (f := fun v => bareContacts G (I \ H) v)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH, huI⟩)
  have hFloorI := hFloor I hI hI9
  change _ + _ ≤ 5 * (I \ H).card + (∑ x ∈ S, bareContacts G (univ \ H) x) +
    2 * (H \ I).card at hMarked
  change q ≤ _ at hCharge
  have hQ : q ≤ 3 := by change S.card = 4 at hWidth; omega
  have hHigh : 4 ≤ bareContacts G (I ∩ H) u := by
    have hPartition := bareContacts_partition (I := I) (H := H) (G := G) u
    change q + bareContacts G (I ∩ H) u = bareContacts G I u at hPartition
    omega
  have hSub : (I ∩ H).filter (Bare G u) ⊆ H.filter (Bare G u) := filter_subset_filter _ inter_subset_right
  have hBareHigh : 4 ≤ bareContacts G H u := by
    have h := card_le_card hSub
    change bareContacts G (I ∩ H) u ≤ bareContacts G H u at h
    omega
  have hSplit := eight_high_total_bare_degree_eq_low_add_high (G := G) H u
  omega

end Erdos151.Order67

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Nine highs at independence nine and with at most six low spokes have
bare grades at most seven. -/
theorem nine_highs_bare_degree_le_seven_of_six_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 9)
    (hAlpha : G.indepNum = 9) (hDegree : ∀ x, G.degree x ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, bareContacts G (univ \ H) x ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) (u : Fin 67) :
    bareDegree G u ≤ 7 := by
  have hGrade := nine_highs_bare_degree_le_eight_of_six_low_spokes hG hH hAlpha hDegree hLow hSpokes hFloor
  by_contra! hBig
  have hu8 : bareDegree G u = 8 := by have := hGrade u; omega
  obtain ⟨I, hI, hI9, huI, hRetained, hWidth, hEach⟩ :=
    nine_high_grade_eight_successor hG hH hAlpha hDegree hLow hSpokes hFloor hu8
  let S := I ∩ H
  have hSpokeSum : (∑ x ∈ S, bareContacts G (univ \ H) x) ≤ 4 * S.card := by
    have h := sum_le_sum (s := S) (fun x hx =>
      nine_high_grade_eight_spokes_le_four hG hH hAlpha hDegree hLow hSpokes hFloor
        (mem_inter.mp hx).2 (hEach x hx))
    simpa [Nat.mul_comm] using h
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hFloorI := hFloor I hI hI9
  have hPart : (I \ H).card + S.card = 9 := (card_sdiff_add_card_inter I H).trans hI9
  have hHighPart : (H \ I).card + S.card = 9 := by
    simpa [S, inter_comm I H, hH] using card_sdiff_add_card_inter H I
  change _ + _ ≤ 5 * (I \ H).card + (∑ x ∈ S, bareContacts G (univ \ H) x) +
    2 * (H \ I).card at hMarked
  change S.card = 4 at hWidth
  omega

end Erdos151.Order67

#print axioms Erdos151.Order67.nine_highs_bare_degree_le_seven_of_six_low_spokes
