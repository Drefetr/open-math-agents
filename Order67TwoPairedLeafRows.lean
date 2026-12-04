import Order67SixLeafTerminalProjection
import Order67ResidualLeafCap

/-! Row restrictions for two paired leaves and two unpaired leaves. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem paired_bare_symm {u v : Fin n} (h : Bare G u v) : Bare G v u := by
  refine ⟨h.1.symm, ?_⟩
  intro hCommon
  obtain ⟨z, hzu, hzv⟩ := hCommon
  exact h.2 ⟨z, hzv, hzu⟩

/-- In a two-pair leaf partition, every projected T row chooses exactly the
two unpaired leaves and one endpoint of each bare pair. -/
theorem paired_leaf_t_row_shape
    {V W P Q : Finset (Fin n)} {a b x : Fin n} {S : Finset (Fin n)}
    (hPart : V = ({a, b} ∪ P) ∪ Q)
    (hab : a ≠ b)
    (hPairs : (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Bare G u v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Bare G u v)
    (hRow : SixLeafTenSevenRow G V W S x) :
    (S ∩ V).card = 4 ∧ a ∈ S ∧ b ∈ S ∧ (S ∩ P).card = 1 ∧ (S ∩ Q).card = 1 := by
  classical
  have hPairP : (S ∩ P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have hu' := mem_inter.mp hu
    have hv' := mem_inter.mp hv
    exact hRow.independent hu'.1 hv'.1 huv (hPairs.1 u hu'.2 v hv'.2 huv).1
  have hPairQ : (S ∩ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have hu' := mem_inter.mp hu
    have hv' := mem_inter.mp hv
    exact hRow.independent hu'.1 hv'.1 huv (hPairs.2 u hu'.2 v hv'.2 huv).1
  have hSingle : ({a, b} ∩ S).card ≤ 2 := by
    calc
      ({a, b} ∩ S).card ≤ (insert a ({b} : Finset (Fin n))).card := card_le_card inter_subset_left
      _ = 2 := by simp [hab]
  have hSub : S ∩ V ⊆ ({a, b} ∩ S) ∪ (S ∩ P) ∪ (S ∩ Q) := by
    intro z hz
    have hzV := (mem_inter.mp hz).2
    rw [hPart] at hzV
    rcases mem_union.mp hzV with hzABP | hzQ
    · rcases mem_union.mp hzABP with hzAB | hzP
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzAB, (mem_inter.mp hz).1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, hzP⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, hzQ⟩)
  have hCount : (S ∩ V).card ≤ 4 := by
    calc
      (S ∩ V).card ≤ (({a, b} ∩ S) ∪ (S ∩ P) ∪ (S ∩ Q)).card := card_le_card hSub
      _ ≤ ({a, b} ∩ S).card + (S ∩ P).card + (S ∩ Q).card := by
        calc
          _ ≤ (({a, b} ∩ S) ∪ (S ∩ P)).card + (S ∩ Q).card := card_union_le _ _
          _ ≤ ({a, b} ∩ S).card + (S ∩ P).card + (S ∩ Q).card := by
            exact Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 4 := by omega
  have hRank := hRow.leaf_rank
  have hFour : (S ∩ V).card = 4 := by omega
  have hVdecompCount : (S ∩ V).card ≤ ({a, b} ∩ S).card +
      (S ∩ P).card + (S ∩ Q).card := by
    calc
      _ ≤ (({a, b} ∩ S) ∪ (S ∩ P) ∪ (S ∩ Q)).card := card_le_card hSub
      _ ≤ _ := by
        calc
          _ ≤ (({a, b} ∩ S) ∪ (S ∩ P)).card + (S ∩ Q).card := card_union_le _ _
          _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have hABCard : ({a, b} ∩ S).card = 2 := by omega
  have hSAB : a ∈ S ∧ b ∈ S := by
    have hEq : {a, b} ∩ S = {a, b} :=
      eq_of_subset_of_card_le inter_subset_left (by simpa [hab] using hABCard.symm.le)
    have hSubAB : {a, b} ⊆ S := by
      intro z hz
      have hz' : z ∈ {a, b} ∩ S := by rw [hEq]; exact hz
      exact (mem_inter.mp hz').2
    constructor
    · exact hSubAB (by simp)
    · exact hSubAB (by simp)
  have hPairPExact : (S ∩ P).card = 1 := by
    omega
  have hPairQExact : (S ∩ Q).card = 1 := by
    omega
  exact ⟨hFour, hSAB.1, hSAB.2, hPairPExact, hPairQExact⟩

/-- A T row cannot select the bare mate of either unpaired leaf. -/
theorem paired_leaf_t_row_omits_unpaired_mates
    {V W P Q : Finset (Fin n)} {a b x ma mb : Fin n} {S : Finset (Fin n)}
    (hPart : V = ({a, b} ∪ P) ∪ Q) (hab : a ≠ b)
    (hPairs : (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Bare G u v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Bare G u v)
    (haMate : Bare G a ma) (hbMate : Bare G b mb)
    (hRow : SixLeafTenSevenRow G V W S x) : ma ∉ S ∧ mb ∉ S := by
  obtain ⟨_, haS, hbS, _, _⟩ := paired_leaf_t_row_shape hPart hab hPairs hRow
  constructor
  · intro hmaS
    exact hRow.independent haS hmaS (by intro h; exact (haMate.1.ne h).elim) haMate.1
  · intro hmbS
    exact hRow.independent hbS hmbS (by intro h; exact (hbMate.1.ne h).elim) hbMate.1

/-- Retention in every T chain implies that the paired mates of unpaired
leaves have no bare neighbours in T; in particular they never occur in any
T row as a chosen T. -/
theorem paired_leaf_mates_have_no_bare_T_neighbors
    {V W P Q T : Finset (Fin n)} {a b ma mb : Fin n}
    {rows : Fin n → Finset (Fin n)}
    (hPart : V = ({a, b} ∪ P) ∪ Q) (hab : a ≠ b)
    (hPairs : (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Bare G u v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Bare G u v)
    (hma : ma ∈ W) (hmb : mb ∈ W)
    (haMate : Bare G a ma) (hbMate : Bare G b mb)
    (hRows : ∀ x ∈ T, SixLeafTenSevenRow G V W (rows x) x)
    (hRetain : ∀ x ∈ T, ∀ y ∈ V ∪ W, Bare G x y → y ∈ rows x) :
    (∀ x ∈ T, ma ∉ rows x ∧ mb ∉ rows x) ∧
      (∀ x ∈ T, ¬ Bare G x ma) ∧ (∀ x ∈ T, ¬ Bare G x mb) := by
  constructor
  · intro x hx
    have hRow := hRows x hx
    exact paired_leaf_t_row_omits_unpaired_mates (V := V) (W := W) (P := P) (Q := Q)
      (a := a) (b := b) (x := x) (ma := ma) (mb := mb) (S := rows x)
      hPart hab hPairs haMate hbMate hRow
  constructor
  · intro x hx hEdge
    have hRow := hRows x hx
    have hNot := paired_leaf_t_row_omits_unpaired_mates (V := V) (W := W) (P := P) (Q := Q)
      (a := a) (b := b) (x := x) (ma := ma) (mb := mb) (S := rows x)
      hPart hab hPairs haMate hbMate hRow
    have hKeep := hRetain x hx ma (mem_union_right _ hma) hEdge
    exact hNot.1 hKeep
  · intro x hx hEdge
    have hRow := hRows x hx
    have hNot := paired_leaf_t_row_omits_unpaired_mates (V := V) (W := W) (P := P) (Q := Q)
      (a := a) (b := b) (x := x) (ma := ma) (mb := mb) (S := rows x)
      hPart hab hPairs haMate hbMate hRow
    have hKeep := hRetain x hx mb (mem_union_right _ hmb) hEdge
    exact hNot.2 hKeep

/-- If a paired leaf is omitted together with its leaf mate, it has no
selected-high bare crossing: its unique high neighbor is the omitted mate. -/
theorem paired_leaf_omission_has_zero_selected_contacts
    {H V S : Finset (Fin n)} {u v : Fin n}
    (hVH : V ⊆ H) (hSH : S ⊆ H)
    (hvV : v ∈ V) (huBare : Bare G u v)
    (hvOmit : v ∉ S) (hUnique : bareContacts G H u = 1) :
    bareContacts G S u = 0 := by
  classical
  have hNeighbors : (H.filter (Bare G u)).card = 1 := by
    simpa [bareContacts] using hUnique
  have hvNeighbor : v ∈ H.filter (Bare G u) :=
    mem_filter.mpr ⟨hVH hvV, huBare⟩
  have hAtMostOne : (H.filter (Bare G u)).card ≤ 1 := by omega
  have hOnly : ∀ z ∈ H.filter (Bare G u), z = v := by
    intro z hz
    have h := (Finset.card_le_one.mp hAtMostOne) z hz v hvNeighbor
    exact h
  have hEmpty : S.filter (Bare G u) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro z hzS hEdge
    have hzH := hSH hzS
    have hzN : z ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hzH, hEdge⟩
    have hzv := hOnly z hzN
    subst z
    exact hvOmit hzS
  change (S.filter (Bare G u)).card = 0
  rw [hEmpty]
  simp

/-- A width-five XI row selecting exactly one of six leaves is impossible
when the leaves contain two bare pairs and every omitted leaf must receive a
selected-high contact. One entire pair is omitted, but its leaves can only
contact each other among the highs. -/
theorem paired_leaf_xi_row_impossible
    {H V P Q S : Finset (Fin n)}
    (hVH : V ⊆ H) (hSH : S ⊆ H)
    (hPsub : P ⊆ V) (hQsub : Q ⊆ V) (hPQ : Disjoint P Q)
    (hPcard : P.card = 2) (hQcard : Q.card = 2)
    (hPMate : ∀ u ∈ P, ∃ v ∈ P, v ≠ u ∧ Bare G u v)
    (hQMate : ∀ u ∈ Q, ∃ v ∈ Q, v ≠ u ∧ Bare G u v)
    (hLeafHigh : ∀ z ∈ V, bareContacts G H z = 1)
    (x : Fin n)
    (hXi : (S ∩ V).card = 1)
    (hOmittedCross : ∀ z ∈ (V \ S).erase x, 0 < bareContacts G S z) : False := by
  classical
  have hMissPair : S ∩ P = ∅ ∨ S ∩ Q = ∅ := by
    by_cases hPempty : S ∩ P = ∅
    · exact Or.inl hPempty
    · by_cases hQempty : S ∩ Q = ∅
      · exact Or.inr hQempty
      · have hpPos : 0 < (S ∩ P).card := Nat.pos_of_ne_zero (fun h => hPempty (card_eq_zero.mp h))
        have hqPos : 0 < (S ∩ Q).card := Nat.pos_of_ne_zero (fun h => hQempty (card_eq_zero.mp h))
        obtain ⟨u, hu⟩ := card_pos.mp hpPos
        obtain ⟨v, hv⟩ := card_pos.mp hqPos
        have hu' := mem_inter.mp hu
        have hv' := mem_inter.mp hv
        have huv : u ≠ v := by
          intro hEq
          subst v
          exact (disjoint_left.mp hPQ) hu'.2 hv'.2
        have hPairSubset : ({u, v} : Finset (Fin n)) ⊆ S ∩ V := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzv
          · exact mem_inter.mpr ⟨hu'.1, hPsub hu'.2⟩
          · have hzEq : z = v := Finset.mem_singleton.mp hzv
            subst z
            exact mem_inter.mpr ⟨hv'.1, hQsub hv'.2⟩
        have hCard := card_le_card hPairSubset
        have hTwo : ({u, v} : Finset (Fin n)).card = 2 := by simp [huv]
        rw [hXi, hTwo] at hCard
        omega
  rcases hMissPair with hPempty | hQempty
  · have hpPos : 0 < P.card := by omega
    obtain ⟨u, huP⟩ := card_pos.mp hpPos
    obtain ⟨v, hvP, hvu, hEdge⟩ := hPMate u huP
    have huOmit : u ∉ S := by
      intro huS
      have huSP : u ∈ S ∩ P := mem_inter.mpr ⟨huS, huP⟩
      rw [hPempty] at huSP
      simp at huSP
    have hvOmit : v ∉ S := by
      intro hvS
      have : v ∈ S ∩ P := mem_inter.mpr ⟨hvS, hvP⟩
      rw [hPempty] at this
      simp at this
    by_cases hxu : u = x
    · have hxv : v ≠ x := by intro h; subst v; exact hvu hxu.symm
      have hvPeer : v ∈ (V \ S).erase x := mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨hPsub hvP, hvOmit⟩⟩
      have hzero := paired_leaf_omission_has_zero_selected_contacts
        (H := H) (V := V) (S := S) (u := v) (v := u) hVH hSH
        (hPsub huP) (paired_bare_symm hEdge) huOmit (hLeafHigh v (hPsub hvP))
      have hNeed := hOmittedCross v hvPeer
      omega
    · have huPeer : u ∈ (V \ S).erase x := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hPsub huP, huOmit⟩⟩
      have hzero := paired_leaf_omission_has_zero_selected_contacts
        (H := H) (V := V) (S := S) (u := u) (v := v) hVH hSH
        (hPsub hvP) hEdge hvOmit (hLeafHigh u (hPsub huP))
      have hNeed := hOmittedCross u huPeer
      omega
  · have hqPos : 0 < Q.card := by omega
    obtain ⟨u, huQ⟩ := card_pos.mp hqPos
    obtain ⟨v, hvQ, hvu, hEdge⟩ := hQMate u huQ
    have huOmit : u ∉ S := by
      intro huS
      have : u ∈ S ∩ Q := mem_inter.mpr ⟨huS, huQ⟩
      rw [hQempty] at this
      simp at this
    have hvOmit : v ∉ S := by
      intro hvS
      have : v ∈ S ∩ Q := mem_inter.mpr ⟨hvS, hvQ⟩
      rw [hQempty] at this
      simp at this
    by_cases hxu : u = x
    · have hxv : v ≠ x := by intro h; subst v; exact hvu hxu.symm
      have hvPeer : v ∈ (V \ S).erase x := mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨hQsub hvQ, hvOmit⟩⟩
      have hzero := paired_leaf_omission_has_zero_selected_contacts
        (H := H) (V := V) (S := S) (u := v) (v := u) hVH hSH
        (hQsub huQ) (paired_bare_symm hEdge) huOmit (hLeafHigh v (hQsub hvQ))
      have hNeed := hOmittedCross v hvPeer
      omega
    · have huPeer : u ∈ (V \ S).erase x := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hQsub huQ, huOmit⟩⟩
      have hzero := paired_leaf_omission_has_zero_selected_contacts
        (H := H) (V := V) (S := S) (u := u) (v := v) hVH hSH
        (hQsub hvQ) hEdge hvOmit (hLeafHigh u (hQsub huQ))
      have hNeed := hOmittedCross u huPeer
      omega

/-- With the source leaf omitted, a singleton XII row of leaf rank three
must choose the other singleton and one endpoint of each bare pair. -/
theorem paired_leaf_singleton_row_shape
    {V P Q S : Finset (Fin n)} {a b source other : Fin n}
    (hPart : V = ({a, b} ∪ P) ∪ Q)
    (hSource : source ∈ ({a, b} : Finset (Fin n)))
    (hOther : other ∈ ({a, b} : Finset (Fin n))) (hDistinct : source ≠ other)
    (hPairs : (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Bare G u v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Bare G u v)
    (hIndependent : G.IsIndepSet S) (hSourceOut : source ∉ S)
    (hRank : (S ∩ V).card = 3) :
    other ∈ S ∧ (S ∩ P).card = 1 ∧ (S ∩ Q).card = 1 := by
  classical
  have hPairP : (S ∩ P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have hu' := mem_inter.mp hu
    have hv' := mem_inter.mp hv
    exact hIndependent hu'.1 hv'.1 huv (hPairs.1 u hu'.2 v hv'.2 huv).1
  have hPairQ : (S ∩ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    have hu' := mem_inter.mp hu
    have hv' := mem_inter.mp hv
    exact hIndependent hu'.1 hv'.1 huv (hPairs.2 u hu'.2 v hv'.2 huv).1
  have hSub : S ∩ V ⊆ ({a, b} ∩ S) ∪ (S ∩ P) ∪ (S ∩ Q) := by
    intro z hz
    have hzV := (mem_inter.mp hz).2
    rw [hPart] at hzV
    rcases mem_union.mp hzV with hzABP | hzQ
    · rcases mem_union.mp hzABP with hzAB | hzP
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzAB, (mem_inter.mp hz).1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, hzP⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, hzQ⟩)
  have hCount : (S ∩ V).card ≤ ({a, b} ∩ S).card + (S ∩ P).card + (S ∩ Q).card := by
    calc
      _ ≤ (({a, b} ∩ S) ∪ (S ∩ P) ∪ (S ∩ Q)).card := card_le_card hSub
      _ ≤ _ := by
        calc
          _ ≤ (({a, b} ∩ S) ∪ (S ∩ P)).card + (S ∩ Q).card := card_union_le _ _
          _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have hABeq : ({source, other} : Finset (Fin n)) = {a, b} := by
    rcases Finset.mem_insert.mp hSource with hs | hs
    · subst source
      have ho : other = b := by
        rcases Finset.mem_insert.mp hOther with ho | ho
        · exact (hDistinct ho.symm).elim
        · exact Finset.mem_singleton.mp ho
      subst other
      simp
    · have hs' : source = b := Finset.mem_singleton.mp hs
      subst source
      have ho : other = a := by
        rcases Finset.mem_insert.mp hOther with ho | ho
        · exact ho
        · exact (hDistinct (Finset.mem_singleton.mp ho).symm).elim
      subst other
      ext z
      simp [or_comm]
  have hSubOther : {a, b} ∩ S ⊆ {other} := by
    intro z hz
    have hzS := (mem_inter.mp hz).2
    have hzAB := (mem_inter.mp hz).1
    have hzSO : z ∈ ({source, other} : Finset (Fin n)) := by rw [hABeq]; exact hzAB
    rcases Finset.mem_insert.mp hzSO with hzSource | hzOther
    · subst z
      exact False.elim (hSourceOut hzS)
    · exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hzOther)
  have hSingletonLe : ({a, b} ∩ S).card ≤ 1 := by
    calc
      ({a, b} ∩ S).card ≤ ({other} : Finset (Fin n)).card := card_le_card hSubOther
      _ = 1 := by simp
  have hSingletonPos : 0 < ({a, b} ∩ S).card := by omega
  have hSingletonCard : ({a, b} ∩ S).card = 1 := by omega
  obtain ⟨z, hz⟩ := card_pos.mp hSingletonPos
  have hzOther := Finset.mem_singleton.mp (hSubOther hz)
  have hOtherS : other ∈ S := by simpa [hzOther] using (mem_inter.mp hz).2
  have hPairPExact : (S ∩ P).card = 1 := by omega
  have hPairQExact : (S ∩ Q).card = 1 := by omega
  exact ⟨hOtherS, hPairPExact, hPairQExact⟩

/-- The two singleton-source XII rows choose each other's leaf and one
endpoint of each pair. Retention of their own mates then forces distinct
nonmark mates; each mate is omitted by the opposite row. -/
theorem paired_leaf_singleton_rows_have_distinct_mates
    {V P Q Sa Sb : Finset (Fin n)} {a b ma mb : Fin n}
    (hPart : V = ({a, b} ∪ P) ∪ Q) (hab : a ≠ b)
    (hPairs : (∀ u ∈ P, ∀ v ∈ P, u ≠ v → Bare G u v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Bare G u v)
    (hIndA : G.IsIndepSet Sa) (hIndB : G.IsIndepSet Sb)
    (hAout : a ∉ Sa) (hBout : b ∉ Sb)
    (hArank : (Sa ∩ V).card = 3) (hBrank : (Sb ∩ V).card = 3)
    (hMateA : Bare G a ma) (hMateB : Bare G b mb)
    (hRetainA : ma ∈ Sa) (hRetainB : mb ∈ Sb) :
    b ∈ Sa ∧ a ∈ Sb ∧ (Sa ∩ P).card = 1 ∧ (Sa ∩ Q).card = 1 ∧
      (Sb ∩ P).card = 1 ∧ (Sb ∩ Q).card = 1 ∧ ma ∈ Sa ∧ mb ∈ Sb ∧
      ma ≠ mb ∧ ma ∉ Sb ∧ mb ∉ Sa := by
  have hShapeA := paired_leaf_singleton_row_shape (S := Sa) (source := a) (other := b)
    hPart (by simp) (by simp) hab hPairs hIndA hAout hArank
  have hShapeB := paired_leaf_singleton_row_shape (S := Sb) (source := b) (other := a)
    hPart (by simp) (by simp) hab.symm hPairs hIndB hBout hBrank
  have hMaOpp : ma ∉ Sb := by
    intro h
    exact hIndB hShapeB.1 h (by
      intro he
      exact hMateA.1.ne he) hMateA.1
  have hMbOpp : mb ∉ Sa := by
    intro h
    exact hIndA hShapeA.1 h (by
      intro he
      exact hMateB.1.ne he) hMateB.1
  have hDistinct : ma ≠ mb := by
    intro hEq
    have hAdj : G.Adj b ma := by simpa [hEq] using hMateB.1
    exact hIndA hShapeA.1 hRetainA hAdj.ne hAdj
  exact ⟨hShapeA.1, hShapeB.1, hShapeA.2.1, hShapeA.2.2,
    hShapeB.2.1, hShapeB.2.2, hRetainA, hRetainB, hDistinct, hMaOpp, hMbOpp⟩

/-- Compose the exact chain alternative with the paired-leaf XI obstruction.
Thus an actual leaf-centered chain in this paired topology has the width-seven
XII rank. -/
theorem paired_leaf_actual_chain_excludes_XI
    {I K H V W P Q : Finset (Fin n)} {x : Fin n} {m : Nat}
    (hV : V.card = 6) (hH : H = V ∪ W) (hHcard : H.card = 14)
    (hxV : x ∈ V) (hIcard : I.card = 9) (hIlow : (I \ H).card = 8)
    (hOld : ∀ z ∈ I, Bare G x z)
    (hChain : OrdinaryEnlargementChain G I K m) (hInd : G.IsIndepSet K)
    (hMax : K.card ≤ 12) (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hFloor : (K.card = 9 → 52 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 10 → 63 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 11 → 74 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) ∧
      (K.card = 12 → 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2))
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hLeafGrade : ∀ z ∈ V, bareDegree G z = 9)
    (hLeafDegree : ∀ z ∈ V, bareContacts G H z = 1)
    (hNonmarkSpokes : ∀ z ∈ W, bareContacts G (univ \ H) z ≤ 7)
    (hPsub : P ⊆ V) (hQsub : Q ⊆ V) (hPQ : Disjoint P Q)
    (hPcard : P.card = 2) (hQcard : Q.card = 2)
    (hPMate : ∀ u ∈ P, ∃ v ∈ P, v ≠ u ∧ Bare G u v)
    (hQMate : ∀ u ∈ Q, ∃ v ∈ Q, v ≠ u ∧ Bare G u v)
    : m = 3 ∧ (K ∩ H).card = 7 ∧ (K ∩ H ∩ V).card ≥ 3 := by
  classical
  rcases six_leaf_terminal_alternatives_of_chain hV hH hHcard hxV hIcard hIlow hOld
      hChain hInd hMax hLow hSpokes hFloor hHigh hLeafGrade hLeafDegree hNonmarkSpokes with
    hXI | hXII
  · obtain ⟨_, _, hOne, _, hPeer⟩ := hXI
    have hVH : V ⊆ H := by rw [hH]; exact subset_union_left
    have hSH : K ∩ H ⊆ H := inter_subset_right
    have hImpossible := paired_leaf_xi_row_impossible hVH hSH hPsub hQsub hPQ
      hPcard hQcard hPMate hQMate hLeafDegree x hOne (by
        intro z hz
        have hzContact := hPeer z hz
        omega)
    exact False.elim hImpossible
  · exact hXII

end Erdos151.Order67
