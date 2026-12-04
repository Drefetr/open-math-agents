import Order67ZeroMarkTenCycle
import Lean.Elab.Tactic.Omega

/-! Counting constraints for cubic grade-ten high subgraphs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- In the cubic-Q case, every Q high has three outside high contacts,
at least two of which have outside high degree at most three. These
incidence bounds and the fourteen-high budget exclude eight or more Q
highs. `L` is the set of low-high-degree outsiders. -/
theorem zero_mark_cubic_q_card_le_seven
    (Q U L : Finset (Fin n))
    (hLU : L ⊆ U) (hTotal : Q.card + U.card ≤ 14)
    (hQOutside : ∀ x ∈ Q, cycleContacts G U x = 3)
    (hQSmall : ∀ x ∈ Q, 2 ≤ cycleContacts G L x)
    (hSmallCap : ∀ y ∈ L, cycleContacts G Q y ≤ 3) : Q.card ≤ 7 := by
  have hSmallLower : 2 * Q.card ≤ ∑ x ∈ Q, cycleContacts G L x := by
    calc
      _ = ∑ _ ∈ Q, (2 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ Q, cycleContacts G L x := sum_le_sum hQSmall
  rw [cycleContacts_comm] at hSmallLower
  have hSmallUpper : (∑ y ∈ L, cycleContacts G Q y) ≤ 3 * L.card := by
    calc
      _ ≤ ∑ _ ∈ L, (3 : Nat) := sum_le_sum hSmallCap
      _ = 3 * L.card := by simp [Nat.mul_comm]
  by_contra hLarge
  have hLCard : 6 ≤ L.card := by omega
  have hUCard : U.card ≤ 6 := by omega
  have hSubCard := card_le_card hLU
  have hLUeq : L = U := eq_of_subset_of_card_le hLU (by omega)
  have hOutside : 3 * Q.card = ∑ x ∈ Q, cycleContacts G U x := by
    calc
      _ = ∑ _ ∈ Q, (3 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ x ∈ Q, cycleContacts G U x := by
        apply sum_congr rfl
        intro x hx
        exact (hQOutside x hx).symm
  rw [cycleContacts_comm] at hOutside
  have hOutsideUpper : (∑ y ∈ U, cycleContacts G Q y) ≤ 3 * U.card := by
    calc
      _ ≤ ∑ _ ∈ U, (3 : Nat) := by
        apply sum_le_sum
        intro y hy
        apply hSmallCap y
        simpa [hLUeq] using hy
      _ = 3 * U.card := by simp [Nat.mul_comm]
  omega

open Classical in
/-- The graph induced by Q, with ordinary adjacency in the projected high
graph. -/
def zeroMarkInducedGraph (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) :
    SimpleGraph Q where
  Adj x y := G.Adj x.val y.val
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := fun _ h => G.irrefl h

open Classical in
theorem zero_mark_induced_degree (Q : Finset (Fin n)) (x : Q) :
    (zeroMarkInducedGraph G Q).degree x = cycleContacts G Q x.val := by
  let F := zeroMarkInducedGraph G Q
  have hImage : (F.neighborFinset x).image Subtype.val = Q.filter (G.Adj x.val) := by
    ext y
    simp only [mem_image, mem_neighborFinset, mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hxy⟩
      exact ⟨⟨y, hy⟩, hxy, rfl⟩
  rw [← F.card_neighborFinset_eq_degree, ← card_image_of_injective _ Subtype.val_injective,
    hImage]
  rfl

open Classical in
/-- A finite three-regular induced graph has even order. -/
theorem zero_mark_cubic_q_card_even
    (Q : Finset (Fin n)) (hDegree : ∀ x ∈ Q, cycleContacts G Q x = 3) :
    Even Q.card := by
  let F := zeroMarkInducedGraph G Q
  have hSum : (∑ x : Q, F.degree x) = 3 * Q.card := by
    simp_rw [show ∀ x : Q, F.degree x = 3 from fun x => by
      rw [show F.degree x = cycleContacts G Q x.val from zero_mark_induced_degree Q x]
      exact hDegree x.val x.property]
    simp [Nat.mul_comm]
  have hEdges := F.sum_degrees_eq_twice_card_edges
  refine ⟨Q.card / 2, ?_⟩
  omega

open Classical in
/-- A nonempty triangle-free cubic graph has at least six vertices. -/
theorem zero_mark_cubic_q_card_ge_six
    (Q : Finset (Fin n)) (hNonempty : Q.Nonempty)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ Q, cycleContacts G Q x = 3) : 6 ≤ Q.card := by
  obtain ⟨x, hx⟩ := hNonempty
  let A := Q.filter (G.Adj x)
  have hACard : A.card = 3 := hDegree x hx
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨haQ, hxa⟩ := mem_filter.mp ha
  have hNeighSub : Q.filter (G.Adj a) ⊆ Q \ A := by
    intro z hz
    obtain ⟨hzQ, haz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzQ, ?_⟩
    intro hzA
    exact hTriangle x a z hxa haz (mem_filter.mp hzA).2
  have hBound := card_le_card hNeighSub
  have haCard : (Q.filter (G.Adj a)).card = 3 := hDegree a haQ
  rw [card_sdiff_of_subset (filter_subset _ _)] at hBound
  change (Q.filter (G.Adj x)).card = 3 at hACard
  omega

open Classical in
/-- A triangle-free cubic graph on six vertices splits into two independent
three-sets with all cross edges. -/
theorem zero_mark_cubic_six_bipartition
    (Q : Finset (Fin n)) (hCard : Q.card = 6)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ Q, cycleContacts G Q x = 3) :
    ∃ A B : Finset (Fin n), A ∪ B = Q ∧ Disjoint A B ∧
      A.card = 3 ∧ B.card = 3 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧
      (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b) := by
  have hNonempty : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hNonempty
  let A := Q.filter (G.Adj x)
  let B := Q \ A
  have hASub : A ⊆ Q := filter_subset _ _
  have hACard : A.card = 3 := hDegree x hx
  have hBCard : B.card = 3 := by
    dsimp [B]
    rw [card_sdiff_of_subset hASub]
    omega
  have hDisj : Disjoint A B := Finset.disjoint_left.mpr (by
    intro z hzA hzB
    exact (mem_sdiff.mp hzB).2 hzA)
  have hUnion : A ∪ B = Q := by
    ext z
    simp only [mem_union, mem_sdiff, B]
    constructor
    · rintro (hzA | ⟨hzQ, _⟩)
      · exact hASub hzA
      · exact hzQ
    · intro hzQ
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · exact Or.inr ⟨hzQ, hzA⟩
  have hAInd : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact hTriangle x a b (mem_filter.mp ha).2 hab (mem_filter.mp hb).2
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    have haQ : a ∈ Q := hASub ha
    have hSub : Q.filter (G.Adj a) ⊆ B := by
      intro z hz
      obtain ⟨hzQ, haz⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨hzQ, fun hzA => hAInd a ha z hzA haz⟩
    have hEq : Q.filter (G.Adj a) = B := by
      apply eq_of_subset_of_card_le hSub
      have hh : (Q.filter (G.Adj a)).card = 3 := hDegree a haQ
      omega
    have hbN : b ∈ Q.filter (G.Adj a) := by rw [hEq]; exact hb
    exact (mem_filter.mp hbN).2
  have hBInd : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    have haQ : a ∈ Q := (mem_sdiff.mp ha).1
    have hSub : A ⊆ Q.filter (G.Adj a) := by
      intro z hz
      exact mem_filter.mpr ⟨hASub hz, (hAB z hz a ha).symm⟩
    have hEq : A = Q.filter (G.Adj a) := by
      apply eq_of_subset_of_card_le hSub
      have hh : (Q.filter (G.Adj a)).card = 3 := hDegree a haQ
      omega
    have hbA : b ∈ A := by
      rw [hEq]
      exact mem_filter.mpr ⟨(mem_sdiff.mp hb).1, hab⟩
    exact (Finset.disjoint_left.mp hDisj) hbA hb
  exact ⟨A, B, hUnion, hDisj, hACard, hBCard, hAInd, hAB, hBInd⟩

/-- Outsiders having at least one contact to a given Q side. -/
noncomputable def cubicOutsideSide (G : SimpleGraph (Fin n))
    (H U : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact U.filter (fun u => ∃ x ∈ H, G.Adj x u)

open Classical in
/-- A three-vertex side needs at least four distinct outsiders. If it had
only three, every side vertex would see all three, so each of those
universal outsiders would spend a deficit unit in every X row. -/
theorem zero_mark_cubic_side_card_ge_four
    (H U : Finset (Fin n)) (deficit : Fin n → Nat)
    (hHCard : H.card = 3)
    (hThree : ∀ x ∈ H, cycleContacts G U x = 3)
    (hBudget : ∀ x ∈ H, (∑ u ∈ U.filter (G.Adj x), deficit u) ≤ 2)
    (hUniversalDeficit : ∀ u ∈ U, (∀ x ∈ H, G.Adj x u) → 1 ≤ deficit u) :
    4 ≤ (cubicOutsideSide G H U).card := by
  let T := cubicOutsideSide G H U
  have hNeighborSub (x : Fin n) (hx : x ∈ H) : U.filter (G.Adj x) ⊆ T := by
    intro u hu
    obtain ⟨huU, hxu⟩ := mem_filter.mp hu
    change u ∈ U.filter (fun y => ∃ z ∈ H, G.Adj z y)
    exact mem_filter.mpr ⟨huU, x, hx, hxu⟩
  have hNonempty : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hNonempty
  have hAtLeast : 3 ≤ T.card := by
    have h := card_le_card (hNeighborSub x hx)
    have hxCard : (U.filter (G.Adj x)).card = 3 := hThree x hx
    omega
  by_contra hNot
  change ¬ 4 ≤ T.card at hNot
  have hTCard : T.card = 3 := by omega
  have hNeighborEq (y : Fin n) (hy : y ∈ H) : U.filter (G.Adj y) = T := by
    apply eq_of_subset_of_card_le (hNeighborSub y hy)
    have hyCard : (U.filter (G.Adj y)).card = 3 := hThree y hy
    omega
  have hEvery (u : Fin n) (hu : u ∈ T) : 1 ≤ deficit u := by
    have huU : u ∈ U := (mem_filter.mp hu).1
    apply hUniversalDeficit u huU
    intro y hy
    have huN : u ∈ U.filter (G.Adj y) := by rw [hNeighborEq y hy]; exact hu
    exact (mem_filter.mp huN).2
  have hLower : T.card ≤ ∑ u ∈ T, deficit u := by
    calc
      _ = ∑ _ ∈ T, (1 : Nat) := by simp
      _ ≤ ∑ u ∈ T, deficit u := sum_le_sum hEvery
  have hUpper := hBudget x hx
  rw [hNeighborEq x hx] at hUpper
  omega

open Classical in
/-- A triangle-free outsider cannot meet both sides of a complete
bipartite high subgraph. -/
theorem zero_mark_cubic_outside_sides_disjoint
    (A B U : Finset (Fin n))
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    Disjoint (cubicOutsideSide G A U) (cubicOutsideSide G B U) := by
  apply Finset.disjoint_left.mpr
  intro u huA huB
  obtain ⟨_, a, haA, hau⟩ := mem_filter.mp huA
  obtain ⟨_, b, hbB, hbu⟩ := mem_filter.mp huB
  exact hTriangle a b u (hAB a haA b hbB) hbu hau

open Classical in
/-- The fourteen-high budget leaves exactly four outsiders on each side. -/
theorem zero_mark_cubic_outside_sides_card
    (A B U : Finset (Fin n)) (deficit : Fin n → Nat)
    (hACard : A.card = 3) (hBCard : B.card = 3) (hUCard : U.card ≤ 8)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hThreeA : ∀ x ∈ A, cycleContacts G U x = 3)
    (hThreeB : ∀ x ∈ B, cycleContacts G U x = 3)
    (hBudgetA : ∀ x ∈ A, (∑ u ∈ U.filter (G.Adj x), deficit u) ≤ 2)
    (hBudgetB : ∀ x ∈ B, (∑ u ∈ U.filter (G.Adj x), deficit u) ≤ 2)
    (hDefA : ∀ u ∈ U, (∀ x ∈ A, G.Adj x u) → 1 ≤ deficit u)
    (hDefB : ∀ u ∈ U, (∀ x ∈ B, G.Adj x u) → 1 ≤ deficit u) :
    (cubicOutsideSide G A U).card = 4 ∧
      (cubicOutsideSide G B U).card = 4 := by
  let P := cubicOutsideSide G A U
  let T := cubicOutsideSide G B U
  have hP : 4 ≤ P.card := zero_mark_cubic_side_card_ge_four A U deficit
    hACard hThreeA hBudgetA hDefA
  have hT : 4 ≤ T.card := zero_mark_cubic_side_card_ge_four B U deficit
    hBCard hThreeB hBudgetB hDefB
  have hDisj : Disjoint P T := zero_mark_cubic_outside_sides_disjoint A B U hTriangle hAB
  have hSub : P ∪ T ⊆ U := by
    intro u hu
    rcases mem_union.mp hu with hu | hu
    · exact (mem_filter.mp hu).1
    · exact (mem_filter.mp hu).1
  have hBound := card_le_card hSub
  rw [card_union_of_disjoint hDisj] at hBound
  change P.card = 4 ∧ T.card = 4
  omega

open Classical in
/-- A cubic side has nine incidences into its outside-side set. -/
theorem zero_mark_cubic_side_incidence
    (H U : Finset (Fin n)) (hHCard : H.card = 3)
    (hThree : ∀ x ∈ H, cycleContacts G U x = 3) :
    (∑ u ∈ cubicOutsideSide G H U, cycleContacts G H u) = 9 := by
  have hTotal : (∑ x ∈ H, cycleContacts G U x) = 9 := by
    calc
      _ = ∑ _ ∈ H, (3 : Nat) := sum_congr rfl hThree
      _ = 9 := by simp [hHCard]
  rw [cycleContacts_comm] at hTotal
  have hSumEq : (∑ u ∈ cubicOutsideSide G H U, cycleContacts G H u) =
      ∑ u ∈ U, cycleContacts G H u := by
    apply sum_subset (filter_subset _ _)
    intro u huU huNot
    have hEmpty : H.filter (G.Adj u) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxH, hux⟩ := mem_filter.mp hx
      apply huNot
      change u ∈ U.filter (fun y => ∃ z ∈ H, G.Adj z y)
      exact mem_filter.mpr ⟨huU, x, hxH, hux.symm⟩
    simp [cycleContacts, hEmpty]
  omega

open Classical in
/-- Nine incidences from four outsiders into a three-set force one
universal outsider. -/
theorem zero_mark_cubic_side_universal
    (H U : Finset (Fin n)) (hHCard : H.card = 3)
    (hSideCard : (cubicOutsideSide G H U).card = 4)
    (hThree : ∀ x ∈ H, cycleContacts G U x = 3) :
    ∃ u ∈ cubicOutsideSide G H U, ∀ x ∈ H, G.Adj x u := by
  have hInc := zero_mark_cubic_side_incidence H U hHCard hThree
  by_contra hNone
  have hCap (u : Fin n) (hu : u ∈ cubicOutsideSide G H U) :
      cycleContacts G H u ≤ 2 := by
    by_contra hNot
    have hSub : H.filter (G.Adj u) ⊆ H := filter_subset _ _
    have hCard := card_le_card hSub
    have hEq : H.filter (G.Adj u) = H := by
      apply eq_of_subset_of_card_le hSub
      have hGreater : 2 < cycleContacts G H u := Nat.lt_of_not_ge hNot
      change 2 < (H.filter (G.Adj u)).card at hGreater
      omega
    apply hNone
    refine ⟨u, hu, ?_⟩
    intro x hx
    have hxN : x ∈ H.filter (G.Adj u) := by rw [hEq]; exact hx
    exact (mem_filter.mp hxN).2.symm
  have hUpper : (∑ u ∈ cubicOutsideSide G H U, cycleContacts G H u) ≤ 8 := by
    calc
      _ ≤ ∑ _ ∈ cubicOutsideSide G H U, (2 : Nat) := sum_le_sum hCap
      _ = 8 := by simp [hSideCard]
  omega

open Classical in
/-- A source sees three of its side's four outsiders, leaving exactly one
omitted outsider that misses the source. -/
theorem zero_mark_cubic_side_omitted
    (H U : Finset (Fin n)) (x : Fin n) (hx : x ∈ H)
    (hSideCard : (cubicOutsideSide G H U).card = 4)
    (hThree : cycleContacts G U x = 3) :
    ∃ omitted ∈ cubicOutsideSide G H U,
      ¬ G.Adj omitted x ∧
      (cubicOutsideSide G H U).erase omitted = U.filter (G.Adj x) := by
  let T := cubicOutsideSide G H U
  let S := U.filter (G.Adj x)
  change T.card = 4 at hSideCard
  have hSCard : S.card = 3 := hThree
  have hSSub : S ⊆ T := by
    intro y hy
    obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
    change y ∈ U.filter (fun z => ∃ a ∈ H, G.Adj a z)
    exact mem_filter.mpr ⟨hyU, x, hx, hxy⟩
  have hDiff : (T \ S).card = 1 := by
    rw [card_sdiff_of_subset hSSub]
    omega
  obtain ⟨omitted, ho⟩ := card_pos.mp (by omega : 0 < (T \ S).card)
  obtain ⟨hoT, hoNotS⟩ := mem_sdiff.mp ho
  have hoU : omitted ∈ U := (mem_filter.mp hoT).1
  have hoMiss : ¬ G.Adj omitted x := by
    intro h
    exact hoNotS (mem_filter.mpr ⟨hoU, h.symm⟩)
  have hSErase : S ⊆ T.erase omitted := by
    intro y hy
    refine mem_erase.mpr ⟨?_, hSSub hy⟩
    intro h
    subst y
    exact hoNotS hy
  have hEraseCard : (T.erase omitted).card = 3 := by
    rw [card_erase_of_mem hoT]
    omega
  have hEq : S = T.erase omitted := eq_of_subset_of_card_le hSErase (by omega)
  exact ⟨omitted, hoT, hoMiss, hEq.symm⟩

open Classical in
/-- The three selected A-side outsiders contribute at least seven A
incidences: all four have nine, and the omitted outsider has at most two. -/
theorem zero_mark_cubic_selected_incidence
    (A U S : Finset (Fin n)) (omitted : Fin n)
    (hOmitted : omitted ∈ U) (hSelected : U.erase omitted = S)
    (hTotal : (∑ y ∈ U, cycleContacts G A y) = 9)
    (hOmittedCap : cycleContacts G A omitted ≤ 2) :
    7 ≤ ∑ y ∈ S, cycleContacts G A y := by
  have hSplit := sum_erase_add U (cycleContacts G A) hOmitted
  rw [hSelected, hTotal] at hSplit
  omega

open Classical in
/-- An outsider missing one vertex of a three-set has at most two contacts
into that set. -/
theorem zero_mark_cubic_missed_contact_cap
    (A : Finset (Fin n)) (x y : Fin n)
    (hACard : A.card = 3) (hx : x ∈ A) (hMiss : ¬ G.Adj y x) :
    cycleContacts G A y ≤ 2 := by
  have hSub : A.filter (G.Adj y) ⊆ A.erase x := by
    intro z hz
    obtain ⟨hzA, hyz⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun h => hMiss (h ▸ hyz), hzA⟩
  have hCount := card_le_card hSub
  rw [card_erase_of_mem hx, hACard] at hCount
  exact hCount

open Classical in
/-- In the K₃,₃ X row, the two omitted A highs contribute at least six
excess contacts, and the universal B-side outsider contributes one more.
`E` contains these three omitted noncenter highs. -/
theorem zero_mark_cubic_x_row_excess
    (A B U S E : Finset (Fin n)) (x omitted universal : Fin n)
    (hACard : A.card = 3) (hBCard : B.card = 3) (hSCard : S.card = 3)
    (hx : x ∈ A) (hBS : Disjoint B S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hSelectedAdjacent : ∀ s ∈ S, G.Adj x s)
    (hOmitted : omitted ∈ U) (hSelected : U.erase omitted = S)
    (hTotal : (∑ y ∈ U, cycleContacts G A y) = 9)
    (hOmittedMiss : ¬ G.Adj omitted x)
    (hAOmitted : A.erase x ⊆ E) (hUniversalE : universal ∈ E)
    (hUniversalOut : universal ∉ A)
    (hUniversal : ∀ b ∈ B, G.Adj universal b) :
    7 ≤ ∑ y ∈ E, (cycleContacts G (B ∪ S) y - 2) := by
  have hOmittedCap := zero_mark_cubic_missed_contact_cap A x omitted hACard hx hOmittedMiss
  have hInc := zero_mark_cubic_selected_incidence A U S omitted hOmitted hSelected
    hTotal hOmittedCap
  rw [cycleContacts_comm] at hInc
  have hXFilter : S.filter (G.Adj x) = S := filter_eq_self.mpr hSelectedAdjacent
  have hXCount : cycleContacts G S x = 3 := by
    unfold cycleContacts
    rw [hXFilter, hSCard]
  have hSplit := sum_erase_add A (cycleContacts G S) hx
  rw [hXCount] at hSplit
  have hOther : 4 ≤ ∑ a ∈ A.erase x, cycleContacts G S a := by omega
  have hRowSplit (a : Fin n) :
      cycleContacts G (B ∪ S) a = cycleContacts G B a + cycleContacts G S a := by
    unfold cycleContacts
    rw [filter_union, card_union_of_disjoint
      (hBS.mono (filter_subset _ _) (filter_subset _ _))]
  have hBCount (a : Fin n) (ha : a ∈ A) : cycleContacts G B a = 3 := by
    have hFilter : B.filter (G.Adj a) = B := filter_eq_self.mpr (hAB a ha)
    unfold cycleContacts
    rw [hFilter, hBCard]
  have hLocal (a : Fin n) (ha : a ∈ A.erase x) :
      cycleContacts G (B ∪ S) a - 2 = 1 + cycleContacts G S a := by
    rw [hRowSplit, hBCount a (mem_erase.mp ha).2]
    omega
  have hLocalSum :
      (∑ a ∈ A.erase x, (cycleContacts G (B ∪ S) a - 2)) =
        2 + ∑ a ∈ A.erase x, cycleContacts G S a := by
    calc
      _ = ∑ a ∈ A.erase x, (1 + cycleContacts G S a) := sum_congr rfl hLocal
      _ = _ := by
        rw [sum_add_distrib]
        simp [card_erase_of_mem hx, hACard]
  have hUniversalCount : 3 ≤ cycleContacts G (B ∪ S) universal := by
    have hFilter : B.filter (G.Adj universal) = B := filter_eq_self.mpr hUniversal
    have hSub : B.filter (G.Adj universal) ⊆ (B ∪ S).filter (G.Adj universal) := by
      intro y hy
      obtain ⟨hyB, huy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_union_left _ hyB, huy⟩
    have hCount := card_le_card hSub
    rw [hFilter, hBCard] at hCount
    exact hCount
  have hUniversalExcess : 1 ≤ cycleContacts G (B ∪ S) universal - 2 := by omega
  have hUniversalNot : universal ∉ A.erase x := fun h => hUniversalOut (mem_erase.mp h).2
  have hSub : insert universal (A.erase x) ⊆ E := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hUniversalE
    · exact hAOmitted hy
  have hGlobal := sum_le_sum_of_subset_of_nonneg (f := fun y => cycleContacts G (B ∪ S) y - 2)
    hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hUniversalNot, hLocalSum] at hGlobal
  omega

open Classical in
/-- Composition with the X-row packing floor and raw upper bound. -/
theorem zero_mark_cubic_x_row_impossible
    (A B U S E : Finset (Fin n)) (x omitted universal : Fin n) (raw : Nat)
    (hACard : A.card = 3) (hBCard : B.card = 3) (hSCard : S.card = 3)
    (hx : x ∈ A) (hBS : Disjoint B S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hSelectedAdjacent : ∀ s ∈ S, G.Adj x s)
    (hOmitted : omitted ∈ U) (hSelected : U.erase omitted = S)
    (hTotal : (∑ y ∈ U, cycleContacts G A y) = 9)
    (hOmittedMiss : ¬ G.Adj omitted x)
    (hAOmitted : A.erase x ⊆ E) (hUniversalE : universal ∈ E)
    (hUniversalOut : universal ∉ A)
    (hUniversal : ∀ b ∈ B, G.Adj universal b)
    (hPacking : 63 + 8 + (∑ y ∈ E, (cycleContacts G (B ∪ S) y - 2)) ≤ raw)
    (hRaw : raw ≤ 77) : False := by
  have h := zero_mark_cubic_x_row_excess A B U S E x omitted universal hACard hBCard
    hSCard hx hBS hAB hSelectedAdjacent hOmitted hSelected hTotal hOmittedMiss
    hAOmitted hUniversalE hUniversalOut hUniversal
  omega

open Classical in
/-- The abstract cubic-X case, composed from the side budgets and an
ambient X-row packing floor. All selected Q neighbors are the opposite
part B; the selected outsiders are the source's U-neighbors. -/
theorem zero_mark_cubic_all_x_impossible
    (A B U : Finset (Fin n)) (deficit raw : Fin n → Nat)
    (hACard : A.card = 3) (hBCard : B.card = 3) (hUCard : U.card ≤ 8)
    (hABDisj : Disjoint A B) (hAUDisj : Disjoint A U) (hBUDisj : Disjoint B U)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hThreeA : ∀ x ∈ A, cycleContacts G U x = 3)
    (hThreeB : ∀ x ∈ B, cycleContacts G U x = 3)
    (hBudgetA : ∀ x ∈ A, (∑ u ∈ U.filter (G.Adj x), deficit u) ≤ 2)
    (hBudgetB : ∀ x ∈ B, (∑ u ∈ U.filter (G.Adj x), deficit u) ≤ 2)
    (hDefA : ∀ u ∈ U, (∀ x ∈ A, G.Adj x u) → 1 ≤ deficit u)
    (hDefB : ∀ u ∈ U, (∀ x ∈ B, G.Adj x u) → 1 ≤ deficit u)
    (hPacking : ∀ x ∈ A,
      63 + 8 + (∑ y ∈ (A ∪ B ∪ U) \ insert x (B ∪ U.filter (G.Adj x)),
        (cycleContacts G (B ∪ U.filter (G.Adj x)) y - 2)) ≤ raw x)
    (hRaw : ∀ x ∈ A, raw x ≤ 77) : False := by
  have hSideCards := zero_mark_cubic_outside_sides_card A B U deficit hACard hBCard
    hUCard hTriangle hAB hThreeA hThreeB hBudgetA hBudgetB hDefA hDefB
  have hSideDisj := zero_mark_cubic_outside_sides_disjoint A B U hTriangle hAB
  have hNonempty : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hNonempty
  let S := U.filter (G.Adj x)
  let E := (A ∪ B ∪ U) \ insert x (B ∪ S)
  have hSCard : S.card = 3 := hThreeA x hx
  have hSSubU : S ⊆ U := filter_subset _ _
  have hSSubA : S ⊆ cubicOutsideSide G A U := by
    intro y hy
    obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
    change y ∈ U.filter (fun z => ∃ a ∈ A, G.Adj a z)
    exact mem_filter.mpr ⟨hyU, x, hx, hxy⟩
  have hBS : Disjoint B S := hBUDisj.mono_right hSSubU
  obtain ⟨omitted, hoSide, hoMiss, hoSelected⟩ :=
    zero_mark_cubic_side_omitted A U x hx hSideCards.1 (hThreeA x hx)
  obtain ⟨universal, huSide, huAll⟩ :=
    zero_mark_cubic_side_universal B U hBCard hSideCards.2 hThreeB
  have huU : universal ∈ U := (mem_filter.mp huSide).1
  have huNotA : universal ∉ A := fun huA => (Finset.disjoint_left.mp hAUDisj) huA huU
  have huNotB : universal ∉ B := fun huB => (Finset.disjoint_left.mp hBUDisj) huB huU
  have huNotS : universal ∉ S := fun huS =>
    (Finset.disjoint_left.mp hSideDisj) (hSSubA huS) huSide
  have hAOmitted : A.erase x ⊆ E := by
    intro y hy
    obtain ⟨hyx, hyA⟩ := mem_erase.mp hy
    refine mem_sdiff.mpr ⟨mem_union_left U (mem_union_left B hyA), ?_⟩
    intro h
    rcases mem_insert.mp h with h | h
    · exact hyx h
    · rcases mem_union.mp h with hyB | hyS
      · exact (Finset.disjoint_left.mp hABDisj) hyA hyB
      · exact (Finset.disjoint_left.mp hAUDisj) hyA (hSSubU hyS)
  have hUniversalE : universal ∈ E := by
    refine mem_sdiff.mpr ⟨mem_union_right (A ∪ B) huU, ?_⟩
    intro h
    rcases mem_insert.mp h with h | h
    · subst universal
      exact (Finset.disjoint_left.mp hAUDisj) hx huU
    · rcases mem_union.mp h with huB | huS
      · exact huNotB huB
      · exact huNotS huS
  apply zero_mark_cubic_x_row_impossible A B (cubicOutsideSide G A U) S E
    x omitted universal (raw x) hACard hBCard hSCard hx hBS hAB
  · intro s hs
    exact (mem_filter.mp hs).2
  · exact hoSide
  · exact hoSelected
  · exact zero_mark_cubic_side_incidence A U hACard hThreeA
  · exact hoMiss
  · exact hAOmitted
  · exact hUniversalE
  · exact huNotA
  · intro b hb
    exact (huAll b hb).symm
  · exact hPacking x hx
  · exact hRaw x hx

end Erdos151.Order67
