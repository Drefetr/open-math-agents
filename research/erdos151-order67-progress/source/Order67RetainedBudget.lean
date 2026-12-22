import Order67TerminalOverlap
import Order67BarePacking

/-! Finite membership counting for the retained-low charge. -/

namespace Erdos151.Order67

open Finset
open scoped BigOperators

/-- Count each retained low's weight once for each mark that retains it. -/
theorem sum_retained_weights {M L : Type*} [DecidableEq L]
    (marks : Finset M) (retained : M → Finset L) (weight : L → ℕ) :
    (∑ i ∈ marks, ∑ l ∈ retained i, weight l) =
      ∑ l ∈ marks.biUnion retained, (marks.filter fun i => l ∈ retained i).card * weight l := by
  calc
    _ = ∑ i ∈ marks, ∑ l ∈ marks.biUnion retained, if l ∈ retained i then weight l else 0 := by
      apply sum_congr rfl
      intro i hi
      have hfilter : ((marks.biUnion retained).filter fun l => l ∈ retained i) = retained i := by
        ext l
        exact ⟨fun hl => (mem_filter.mp hl).2,
          fun hl => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hl⟩, hl⟩⟩
      rw [← sum_filter, hfilter]
    _ = ∑ l ∈ marks.biUnion retained, ∑ i ∈ marks, if l ∈ retained i then weight l else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l _
      rw [← sum_filter]
      exact sum_const_nat fun _ _ => rfl

/-- If each retained low is a contact of its own mark, twice the total number
of retention memberships is bounded by twice the number of distinct retained
lows plus the aggregate budget for contacts to other marks. -/
theorem retained_charge_budget {M L : Type*} [DecidableEq M] [DecidableEq L]
    (marks : Finset M) (retained : M → Finset L) (contacts : L → Finset M)
    (capacity : M → ℕ)
    (hcontact : ∀ i ∈ marks, ∀ l ∈ retained i, i ∈ contacts l)
    (hcapacity : ∀ i ∈ marks,
      (∑ j ∈ marks.erase i, ((retained i).filter fun l => j ∈ contacts l).card) ≤ capacity i) :
    2 * (∑ i ∈ marks, (retained i).card) ≤
      2 * (marks.biUnion retained).card + ∑ i ∈ marks, capacity i := by
  let lows := marks.biUnion retained
  let memberships (l : L) := (marks.filter fun i => l ∈ retained i).card
  let contactCount (l : L) := (marks ∩ contacts l).card
  have hpositive : ∀ l ∈ lows, 1 ≤ memberships l := by
    intro l hl
    obtain ⟨i, hi, hil⟩ := mem_biUnion.mp hl
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hil⟩⟩
  have hsubset : ∀ l ∈ lows, memberships l ≤ contactCount l := by
    intro l _
    apply card_le_card
    intro i hi
    obtain ⟨him, hil⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨him, hcontact i him l hil⟩
  have htotal : (∑ i ∈ marks, (retained i).card) = ∑ l ∈ lows, memberships l := by
    simpa only [← card_eq_sum_ones, Nat.mul_one] using
      sum_retained_weights marks retained (fun _ => 1)
  have hsplit : (∑ l ∈ lows, memberships l) =
      lows.card + ∑ l ∈ lows, (memberships l - 1) := by
    calc
      _ = ∑ l ∈ lows, (1 + (memberships l - 1)) := by
        refine sum_congr rfl fun l hl => ?_
        have hp := hpositive l hl
        omega
      _ = _ := by rw [sum_add_distrib, ← card_eq_sum_ones]
  have hrepeat : 2 * (∑ l ∈ lows, (memberships l - 1)) ≤
      ∑ l ∈ lows, memberships l * (contactCount l - 1) := by
    have hb := retained_spoke_overlap_bound lows memberships contactCount hpositive hsubset
    omega
  have hrow (i : M) (hi : i ∈ marks) :
      (∑ l ∈ retained i, (contactCount l - 1)) =
        ∑ j ∈ marks.erase i, ((retained i).filter fun l => j ∈ contacts l).card := by
    calc
      _ = ∑ l ∈ retained i, ((marks.erase i).filter fun j => j ∈ contacts l).card := by
        apply sum_congr rfl
        intro l hl
        have hmem : i ∈ marks ∩ contacts l := mem_inter.mpr ⟨hi, hcontact i hi l hl⟩
        have herase : (marks ∩ contacts l).erase i =
            (marks.erase i).filter (fun j => j ∈ contacts l) := by
          ext j
          simp only [mem_erase, mem_inter, mem_filter, and_assoc]
        change (marks ∩ contacts l).card - 1 = _
        rw [← card_erase_of_mem hmem, herase]
      _ = ∑ l ∈ retained i, ∑ j ∈ marks.erase i, if j ∈ contacts l then (1 : ℕ) else 0 := by
        simp only [card_eq_sum_ones, sum_filter]
      _ = ∑ j ∈ marks.erase i, ∑ l ∈ retained i, if j ∈ contacts l then (1 : ℕ) else 0 :=
        sum_comm
      _ = _ := by simp only [card_eq_sum_ones, sum_filter]
  have hcharge : (∑ l ∈ lows, memberships l * (contactCount l - 1)) ≤
      ∑ i ∈ marks, capacity i := by
    calc
      _ = ∑ i ∈ marks, ∑ l ∈ retained i, (contactCount l - 1) :=
        (sum_retained_weights marks retained _).symm
      _ ≤ _ := sum_le_sum fun i hi => (hrow i hi).trans_le (hcapacity i hi)
  calc
    _ = 2 * lows.card + 2 * (∑ l ∈ lows, (memberships l - 1)) := by
      rw [htotal, hsplit, Nat.mul_add]
    _ ≤ _ := Nat.add_le_add_left (hrepeat.trans hcharge) _

/-- The available charge for retained contacts to other marked highs in a terminal. -/
noncomputable def bareRetainedCapacity {n : ℕ} (G : SimpleGraph (Fin n))
    (H M I : Finset (Fin n)) (m : Fin n) : ℕ :=
  (∑ j ∈ (M \ I).erase m, (2 - bareContacts G (I ∩ H) j)) + bareRemainingExcess G H I m

/-- For marked independent terminals, twice the total number of retained low memberships
is at most twice the number of low vertices plus the total charge capacity. -/
theorem bare_retained_low_budget {n : ℕ} {G : SimpleGraph (Fin n)} {H M : Finset (Fin n)}
    (I : Fin n → Finset (Fin n)) (hM : M ⊆ H) (hI : ∀ m ∈ M, G.IsIndepSet (I m)) :
    2 * (∑ m ∈ M, (bareRetainedLows G H (I m) m).card) ≤
      2 * (n - H.card) + ∑ m ∈ M, bareRetainedCapacity G H M (I m) m := by
  classical
  let retained (m : Fin n) := bareRetainedLows G H (I m) m
  let contacts (l : Fin n) := M.filter fun j => Bare G j l
  let capacity (m : Fin n) := bareRetainedCapacity G H M (I m) m
  have hOwn : ∀ m ∈ M, ∀ l ∈ retained m, m ∈ contacts l := by
    intro m hm l hl
    exact mem_filter.mpr ⟨hm, (mem_filter.mp hl).2⟩
  have hEach : ∀ m ∈ M,
      (∑ j ∈ M.erase m, ((retained m).filter fun l => j ∈ contacts l).card) ≤ capacity m := by
    intro m hm
    have hSame (j : Fin n) (hj : j ∈ M.erase m) :
        ((retained m).filter fun l => j ∈ contacts l).card = bareContacts G (retained m) j := by
      change ((retained m).filter fun l => j ∈ contacts l).card = ((retained m).filter (Bare G j)).card
      congr 1
      ext l
      simp [contacts, (mem_erase.mp hj).2]
    calc
      _ = ∑ j ∈ M.erase m, bareContacts G (retained m) j := sum_congr rfl hSame
      _ ≤ _ := sum_bareContacts_retained_le_shortage_add_remaining_excess (hI m hm) hM
  have hOutside : M.biUnion retained ⊆ univ \ H := by
    intro l hl
    obtain ⟨m, _, hlm⟩ := mem_biUnion.mp hl
    exact mem_sdiff.mpr ⟨mem_univ l, (mem_sdiff.mp (mem_filter.mp hlm).1).2⟩
  have hCount : (univ \ H).card = n - H.card := by
    have heq := card_sdiff_add_card_eq_card (s := H) (t := univ) (subset_univ H)
    simp only [card_univ, Fintype.card_fin] at heq
    omega
  calc
    _ ≤ 2 * (M.biUnion retained).card + ∑ m ∈ M, capacity m :=
      retained_charge_budget M retained contacts capacity hOwn hEach
    _ ≤ 2 * (univ \ H).card + ∑ m ∈ M, capacity m :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card hOutside)) _
    _ = _ := by rw [hCount]

/-- Twice the number of retained low neighbors minus the available contact charge. -/
noncomputable def bareRetainedCharge {n : ℕ} (G : SimpleGraph (Fin n))
    (H M I : Finset (Fin n)) (m : Fin n) : ℤ :=
  2 * ((bareRetainedLows G H I m).card : ℤ) - (bareRetainedCapacity G H M I m : ℤ)

/-- A local terminal's charge includes the shortage at omitted unmarked highs
in addition to the contribution from its floor, retained spokes and chosen deficits. -/
theorem bare_retained_charge_lower_with_unmarked_shortage
    {n : ℕ} {G : SimpleGraph (Fin n)}
    {I H M : Finset (Fin n)} {m : Fin n} {floor : ℕ}
    (hI : G.IsIndepSet I) (hM : M ⊆ H) (hmH : m ∈ H) (hmI : m ∉ I)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ j ∈ univ \ I, min (bareContacts G I j) 2) :
    (floor : ℤ) + 3 * ((bareRetainedLows G H I m).card : ℤ) +
        ((∑ x ∈ I ∩ H, (8 - bareContacts G (univ \ H) x) : ℕ) : ℤ) +
        ((∑ j ∈ (H \ (M ∪ I)).erase m, (2 - bareContacts G (I ∩ H) j) : ℕ) : ℤ) ≤
      5 * (I.card : ℤ) + ((I ∩ H).card : ℤ) + 2 * (H.card : ℤ) +
        bareRetainedCharge G H M I m := by
  classical
  have hSub : (M \ I).erase m ⊆ (H \ I).erase m := by
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    obtain ⟨hmem, hout⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hM hmem, hout⟩⟩
  have hUnmarked : ((H \ I).erase m) \ ((M \ I).erase m) = (H \ (M ∪ I)).erase m := by
    ext j
    simp only [mem_sdiff, mem_erase, mem_union]
    tauto
  have hShort := sum_sdiff (f := fun j => 2 - bareContacts G (I ∩ H) j) hSub
  rw [hUnmarked] at hShort
  have hCap := bare_terminal_remaining_excess_cap hI hmH hmI hLow hSpokes hFloor
  have hNat : floor + (bareRetainedLows G H I m).card +
        (∑ x ∈ I ∩ H, (8 - bareContacts G (univ \ H) x)) +
        (∑ j ∈ (H \ (M ∪ I)).erase m, (2 - bareContacts G (I ∩ H) j)) +
        bareRetainedCapacity G H M I m ≤ 5 * I.card + (I ∩ H).card + 2 * H.card := by
    unfold bareRetainedCapacity
    omega
  have hInt : (floor : ℤ) + ((bareRetainedLows G H I m).card : ℤ) +
        ((∑ x ∈ I ∩ H, (8 - bareContacts G (univ \ H) x) : ℕ) : ℤ) +
        ((∑ j ∈ (H \ (M ∪ I)).erase m, (2 - bareContacts G (I ∩ H) j) : ℕ) : ℤ) +
        (bareRetainedCapacity G H M I m : ℤ) ≤
      5 * (I.card : ℤ) + ((I ∩ H).card : ℤ) + 2 * (H.card : ℤ) := by
    exact_mod_cast hNat
  unfold bareRetainedCharge
  omega

/-- The local charge bound using the floor, retained spokes and chosen deficits. -/
theorem bare_retained_charge_lower {n : ℕ} {G : SimpleGraph (Fin n)}
    {I H M : Finset (Fin n)} {m : Fin n} {floor : ℕ}
    (hI : G.IsIndepSet I) (hM : M ⊆ H) (hmH : m ∈ H) (hmI : m ∉ I)
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ j ∈ univ \ I, min (bareContacts G I j) 2) :
    (floor : ℤ) + 3 * ((bareRetainedLows G H I m).card : ℤ) +
        ((∑ x ∈ I ∩ H, (8 - bareContacts G (univ \ H) x) : ℕ) : ℤ) ≤
      5 * (I.card : ℤ) + ((I ∩ H).card : ℤ) + 2 * (H.card : ℤ) +
        bareRetainedCharge G H M I m := by
  have h := bare_retained_charge_lower_with_unmarked_shortage hI hM hmH hmI hLow hSpokes hFloor
  omega

/-- The retained-low budget in signed form, allowing negative individual charges. -/
theorem sum_bareRetainedCharge_le {n : ℕ} {G : SimpleGraph (Fin n)} {H M : Finset (Fin n)}
    (I : Fin n → Finset (Fin n)) (hM : M ⊆ H) (hI : ∀ m ∈ M, G.IsIndepSet (I m)) :
    (∑ m ∈ M, bareRetainedCharge G H M (I m) m) ≤ 2 * ((n - H.card : ℕ) : ℤ) := by
  have hBound := bare_retained_low_budget I hM hI
  have hInt : 2 * (∑ m ∈ M, ((bareRetainedLows G H (I m) m).card : ℤ)) ≤
      2 * ((n - H.card : ℕ) : ℤ) + ∑ m ∈ M, (bareRetainedCapacity G H M (I m) m : ℤ) := by
    exact_mod_cast hBound
  simp only [bareRetainedCharge, sum_sub_distrib, ← mul_sum]
  omega

/-- The order-67 bound on the numbers of the two marked types. The individual
charge estimates and retention of old high neighbors enter as hypotheses. -/
theorem retained_XY_budget {G : SimpleGraph (Fin 67)} {H X Y : Finset (Fin 67)}
    (I : Fin 67 → Finset (Fin 67)) (hH : H.card = 14) (hDisjoint : Disjoint X Y)
    (hM : X ∪ Y ⊆ H) (hI : ∀ m ∈ X ∪ Y, G.IsIndepSet (I m))
    (hX : 9 ≤ X.card) (hY : ∀ y ∈ Y, bareContacts G H y = 4)
    (hKeep : ∀ x ∈ X, ∀ y ∈ Y, Bare G x y → y ∈ I x)
    (hCostX : ∀ x ∈ X, (8 : ℤ) + ((I x ∩ Y).card : ℤ) ≤
      bareRetainedCharge G H (X ∪ Y) (I x) x)
    (hCostY : ∀ y ∈ Y, (9 : ℤ) ≤ bareRetainedCharge G H (X ∪ Y) (I y) y) :
    X.card * (8 + Y.card) ≤ 106 := by
  classical
  have hXH : X ⊆ H := subset_union_left.trans hM
  have hOldY (y : Fin 67) (hy : y ∈ Y) : X.card - 9 ≤ bareContacts G X y := by
    have hyOutside : y ∈ H \ X := mem_sdiff.mpr
      ⟨hM (mem_union_right X hy), fun hyX => disjoint_left.mp hDisjoint hyX hy⟩
    have hOutside : bareContacts G (H \ X) y ≤ ((H \ X).erase y).card := by
      apply card_le_card
      intro v hv
      obtain ⟨hvOut, hvBare⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨hvBare.1.ne.symm, hvOut⟩
    have hPart := bareContacts_partition (G := G) (I := H) (H := X) y
    rw [inter_eq_right.mpr hXH, hY y hy] at hPart
    have hCount := card_sdiff_add_card_eq_card hXH
    have hErase := card_erase_add_one hyOutside
    omega
  have hRetained (x : Fin 67) (hx : x ∈ X) : bareContacts G Y x ≤ (I x ∩ Y).card := by
    apply card_le_card
    intro y hy
    obtain ⟨hyY, hBare⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨hKeep x hx y hyY hBare, hyY⟩
  have hIncidence : Y.card * (X.card - 9) ≤ ∑ x ∈ X, (I x ∩ Y).card := by
    calc
      _ = ∑ _y ∈ Y, (X.card - 9) := by simp
      _ ≤ ∑ y ∈ Y, bareContacts G X y := sum_le_sum hOldY
      _ = ∑ x ∈ X, bareContacts G Y x := (sum_bareContacts_comm X Y).symm
      _ ≤ _ := sum_le_sum hRetained
  have hCharge : (∑ x ∈ X, bareRetainedCharge G H (X ∪ Y) (I x) x) +
      (∑ y ∈ Y, bareRetainedCharge G H (X ∪ Y) (I y) y) ≤ 106 := by
    simpa [hH, sum_union hDisjoint] using (sum_bareRetainedCharge_le I hM hI)
  have hLowerX := sum_le_sum (s := X) hCostX
  have hLowerY := sum_le_sum (s := Y) hCostY
  rw [sum_add_distrib] at hLowerX
  have hXConst : (∑ _x ∈ X, (8 : ℤ)) = 8 * (X.card : ℤ) := by simp [mul_comm]
  have hYConst : (∑ _y ∈ Y, (9 : ℤ)) = 9 * (Y.card : ℤ) := by simp [mul_comm]
  rw [hXConst] at hLowerX
  rw [hYConst] at hLowerY
  have hIncidenceInt : ((Y.card * (X.card - 9) : ℕ) : ℤ) ≤
      ∑ x ∈ X, ((I x ∩ Y).card : ℤ) := by exact_mod_cast hIncidence
  have hNat : 8 * X.card + 9 * Y.card + Y.card * (X.card - 9) ≤ 106 := by
    have hInt : ((8 * X.card + 9 * Y.card + Y.card * (X.card - 9) : ℕ) : ℤ) ≤ 106 := by
      push_cast
      omega
    exact_mod_cast hInt
  have hMul : 9 * Y.card + Y.card * (X.card - 9) = X.card * Y.card := by
    rw [Nat.mul_comm Y.card (X.card - 9), ← Nat.add_mul]
    congr 1
    omega
  rw [Nat.mul_add, Nat.mul_comm X.card 8, ← hMul, ← Nat.add_assoc]
  exact hNat

/-- The order-67 marked type bound derived from the twelve- and thirteen-terminal
profiles, their effective degree floors, and retention of old high neighbors. -/
theorem retained_XY_budget_from_terminal_profiles
    {G : SimpleGraph (Fin 67)} {H X Y : Finset (Fin 67)}
    (I : Fin 67 → Finset (Fin 67)) (hH : H.card = 14) (hDisjoint : Disjoint X Y)
    (hM : X ∪ Y ⊆ H) (hI : ∀ m ∈ X ∪ Y, G.IsIndepSet (I m))
    (hX : 9 ≤ X.card)
    (hTypeY : ∀ y ∈ Y, bareContacts G H y = 4 ∧ bareContacts G (univ \ H) y = 7)
    (hKeep : ∀ x ∈ X, ∀ y ∈ Y, Bare G x y → y ∈ I x)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 8)
    (hMaxDegree : ∀ v ∈ H, bareDegree G v ≤ 11)
    (hDegreeEleven : ∀ v ∈ H, bareDegree G v = 11 → bareContacts G (univ \ H) v ≤ 7)
    (hProfile : ∀ m ∈ X ∪ Y,
      ((I m).card = 12 ∧ (I m ∩ H).card = 6 ∧ 6 ≤ (bareRetainedLows G H (I m) m).card) ∨
      ((I m).card = 13 ∧ (I m ∩ H).card ≤ 8 ∧ 5 ≤ (bareRetainedLows G H (I m) m).card))
    (hEffective : ∀ m ∈ X ∪ Y,
      (if (I m).card = 12 then 84 else 95) ≤ ∑ j ∈ univ \ I m, min (bareContacts G (I m) j) 2)
    (hGradeY : ∀ y ∈ Y, (I y).card = 12 → 62 ≤ ∑ v ∈ I y ∩ H, bareDegree G v) :
    X.card * (8 + Y.card) ≤ 106 := by
  classical
  let deficit (m : Fin 67) := ∑ v ∈ I m ∩ H, (8 - bareContacts G (univ \ H) v)
  have hYH : Y ⊆ H := subset_union_right.trans hM
  have hCharge (m : Fin 67) (hm : m ∈ X ∪ Y) :
      (if (I m).card = 12 then (8 : ℤ) else 9) + (deficit m : ℤ) ≤
        bareRetainedCharge G H (X ∪ Y) (I m) m := by
    have hRetain : 0 < (bareRetainedLows G H (I m) m).card := by
      rcases hProfile m hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    have hOmitted : m ∉ I m := by
      intro hmem
      obtain ⟨v, hv⟩ := card_pos.mp hRetain
      obtain ⟨hvLow, hBare⟩ := mem_filter.mp hv
      exact hI m hm hmem (mem_sdiff.mp hvLow).1 hBare.1.ne hBare.1
    have hBound := bare_retained_charge_lower (hI m hm) hM (hM hm) hOmitted
      (fun v hv => hLow v (mem_sdiff.mp hv).2)
      (fun v hv => hSpokes v (mem_inter.mp hv).2) (hEffective m hm)
    change ((if (I m).card = 12 then 84 else 95 : ℕ) : ℤ) +
      3 * ((bareRetainedLows G H (I m) m).card : ℤ) + (deficit m : ℤ) ≤
        5 * ((I m).card : ℤ) + ((I m ∩ H).card : ℤ) + 2 * (H.card : ℤ) +
          bareRetainedCharge G H (X ∪ Y) (I m) m at hBound
    rcases hProfile m hm with ⟨hn, ht, hr⟩ | ⟨hn, ht, hr⟩
    · simp [hn, ht, hH] at hBound ⊢
      omega
    · simp [hn, hH] at hBound ⊢
      omega
  apply retained_XY_budget I hH hDisjoint hM hI hX (fun y hy => (hTypeY y hy).1) hKeep
  · intro x hx
    have hSub : I x ∩ Y ⊆ I x ∩ H := inter_subset_inter_left hYH
    have hIncidence : (I x ∩ Y).card ≤ deficit x := by
      calc
        _ = ∑ _v ∈ I x ∩ Y, (1 : ℕ) := card_eq_sum_ones _
        _ = ∑ v ∈ I x ∩ Y, (8 - bareContacts G (univ \ H) v) := by
          apply sum_congr rfl
          intro v hv
          rw [(hTypeY v (mem_inter.mp hv).2).2]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
    have hBound := hCharge x (mem_union_left Y hx)
    split at hBound <;> omega
  · intro y hy
    have hBound := hCharge y (mem_union_right X hy)
    by_cases hn : (I y).card = 12
    · have ht : (I y ∩ H).card = 6 := by
        rcases hProfile y (mem_union_right X hy) with ⟨_, h, _⟩ | ⟨hn', _, _⟩
        · exact h
        · omega
      have hGrade : (∑ v ∈ I y ∩ H, bareDegree G v) ≤ 60 + deficit y := by
        calc
          _ ≤ ∑ v ∈ I y ∩ H, (10 + (8 - bareContacts G (univ \ H) v)) := by
            apply sum_le_sum
            intro v hv
            have hvH := (mem_inter.mp hv).2
            have hMax := hMaxDegree v hvH
            by_cases hEleven : bareDegree G v = 11
            · have hSeven := hDegreeEleven v hvH hEleven
              omega
            · omega
          _ = _ := by simp [deficit, sum_add_distrib, ht]
      have hTwo : 2 ≤ deficit y := by have := hGradeY y hy hn; omega
      rw [if_pos hn] at hBound
      omega
    · rw [if_neg hn] at hBound
      omega

/-- An omitted high that touches a retained low has at most one high contact
plus the excess remaining after the high crossings have been charged. -/
private theorem bare_high_contacts_of_shared_retained_low
    {n : ℕ} {G : SimpleGraph (Fin n)} {H I : Finset (Fin n)} {m j l : Fin n}
    (hI : G.IsIndepSet I) (hjH : j ∈ H) (hjm : j ≠ m) (hjDegree : bareContacts G H j ≤ 2)
    (hl : l ∈ bareRetainedLows G H I m) (hjl : Bare G j l) :
    j ∉ I ∧ bareContacts G (I ∩ H) j ≤ 1 + bareRemainingExcess G H I m := by
  classical
  have hlLow := (mem_filter.mp hl).1
  have hjI : j ∉ I := fun hj => hI hj (mem_sdiff.mp hlLow).1 hjl.1.ne hjl.1
  refine ⟨hjI, ?_⟩
  let V := (H \ I).erase m
  let O := (univ \ I).erase m
  let high (v : Fin n) := bareContacts G (I ∩ H) v - 2
  let full (v : Fin n) := bareContacts G I v - 2
  have hVO : V ⊆ O := by
    intro v hv
    obtain ⟨hvne, hv⟩ := mem_erase.mp hv
    exact mem_erase.mpr ⟨hvne, mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩⟩
  have hjV : j ∈ V := mem_erase.mpr ⟨hjm, mem_sdiff.mpr ⟨hjH, hjI⟩⟩
  have hRest : (∑ v ∈ V.erase j, high v) ≤ ∑ v ∈ O.erase j, full v := by
    calc
      _ ≤ ∑ v ∈ V.erase j, full v := by
        apply sum_le_sum
        intro v _
        apply Nat.sub_le_sub_right
        apply card_le_card
        exact filter_subset_filter _ inter_subset_left
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset_erase j hVO)
        (fun _ _ _ => Nat.zero_le _)
  have hHigh := sum_erase_add V high hjV
  have hFull := sum_erase_add O full (hVO hjV)
  have hAllowance : full j - high j ≤ bareRemainingExcess G H I m := by
    change full j - high j ≤ (∑ v ∈ O, full v) - (∑ v ∈ V, high v)
    omega
  have hContact : 1 ≤ bareContacts G (I \ H) j :=
    card_pos.mpr ⟨l, mem_filter.mpr ⟨hlLow, hjl⟩⟩
  have hPart := bareContacts_partition (G := G) (I := I) (H := H) j
  have hTop : bareContacts G (I ∩ H) j ≤ 2 :=
    (card_le_card (filter_subset_filter _ inter_subset_right)).trans hjDegree
  change (bareContacts G I j - 2) - (bareContacts G (I ∩ H) j - 2) ≤
    bareRemainingExcess G H I m at hAllowance
  rw [Nat.sub_eq_zero_of_le hTop, Nat.sub_zero] at hAllowance
  omega

/-- More retained memberships than low vertices forces two marks to omit
one another and each to have a low enough high crossing count at the other. -/
theorem bare_retained_budget_forces_weak_pair
    {n : ℕ} {G : SimpleGraph (Fin n)} {H M : Finset (Fin n)}
    (I : Fin n → Finset (Fin n)) (hM : M ⊆ H) (hI : ∀ i ∈ M, G.IsIndepSet (I i))
    (hDegree : ∀ i ∈ M, bareContacts G H i ≤ 2)
    (hSize : n - H.card < ∑ i ∈ M, (bareRetainedLows G H (I i) i).card) :
    ∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧ j ∉ I i ∧ i ∉ I j ∧
      bareContacts G (I i ∩ H) j ≤ 1 + bareRemainingExcess G H (I i) i ∧
      bareContacts G (I j ∩ H) i ≤ 1 + bareRemainingExcess G H (I j) j := by
  classical
  let R (i : Fin n) := bareRetainedLows G H (I i) i
  have hShare : ∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧ ∃ l ∈ R i, l ∈ R j := by
    by_contra! hNoShare
    have hDisjoint : (M : Set (Fin n)).PairwiseDisjoint R := by
      intro i hi j hj hij
      exact disjoint_left.mpr fun l hli hlj => hNoShare i hi j hj hij l hli hlj
    have hUnion : M.biUnion R ⊆ univ \ H := by
      intro l hl
      obtain ⟨i, _, hli⟩ := mem_biUnion.mp hl
      exact mem_sdiff.mpr ⟨mem_univ l, (mem_sdiff.mp (mem_filter.mp hli).1).2⟩
    have hCount := card_le_card hUnion
    rw [card_biUnion hDisjoint, card_sdiff_of_subset (subset_univ H), card_univ,
      Fintype.card_fin] at hCount
    exact (not_lt_of_ge hCount) hSize
  obtain ⟨i, hi, j, hj, hij, l, hli, hlj⟩ := hShare
  obtain ⟨hOmitJ, hBoundJ⟩ := bare_high_contacts_of_shared_retained_low
    (hI i hi) (hM hj) hij.symm (hDegree j hj) hli (mem_filter.mp hlj).2
  obtain ⟨hOmitI, hBoundI⟩ := bare_high_contacts_of_shared_retained_low
    (hI j hj) (hM hi) hij (hDegree i hi) hlj (mem_filter.mp hli).2
  exact ⟨i, hi, j, hj, hij, hOmitJ, hOmitI, hBoundJ, hBoundI⟩

end Erdos151.Order67
