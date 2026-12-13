import Order67ThirteenHighElevenRootedNineSevenFullGradeRowsLuna

/-! A Boolean version of the relaxed local-row test used by the rooted
finite filter, and transport of an actual `Feasible` row into that test. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open RankElevenLowIncidence
open scoped Classical

noncomputable def rootedFiniteRowContacts (F : SimpleGraph (Fin 13))
    (S : Finset (Fin 13)) (i : Fin 13) : Nat :=
  (S.filter (F.Adj i)).card

noncomputable def rootedFiniteOutsideExcess (F : SimpleGraph (Fin 13))
    (S : Finset (Fin 13)) : Nat :=
  ∑ j ∈ Finset.univ \ S, (rootedFiniteRowContacts F S j - 2)

def rootedFiniteRawRowTest (F : SimpleGraph (Fin 13)) (i : Fin 13)
    (S : Finset (Fin 13)) (n : Nat) : Prop :=
  4 ≤ S.card ∧ S.card ≤ n ∧ i ∉ S ∧
  (n = 9 ∨ n = 10 ∨ n = 11) ∧
  F.IsIndepSet S ∧
  rootedFiniteRowContacts F Finset.univ i - rootedFiniteRowContacts F S i ≤ n - 9 ∧
  S.card - rootedFiniteRowContacts F S i ≤ 2 * (n - 9) ∧
  (6 * n - 47) + rootedFiniteOutsideExcess F S +
      max 0 (18 - n - max 2 (rootedFiniteRowContacts F S i)) ≤ 4 * S.card

noncomputable def rootedFiniteRawRowTestBool (F : SimpleGraph (Fin 13)) (i : Fin 13)
    (S : Finset (Fin 13)) (n : Nat) : Bool := by
  classical
  exact decide (rootedFiniteRawRowTest F i S n)

theorem rootedFiniteRawRowTestBool_eq_true
    {F : SimpleGraph (Fin 13)} {i : Fin 13} {S : Finset (Fin 13)} {n : Nat}
    (h : rootedFiniteRawRowTest F i S n) : rootedFiniteRawRowTestBool F i S n = true := by
  classical
  simp [rootedFiniteRawRowTestBool, h]

private noncomputable def rootedLabelSupport (f : Fin 13 ↪ Fin 67)
    (S : Finset (Fin 67)) : Finset (Fin 13) :=
  Finset.univ.filter (fun j => f j ∈ S)

private theorem rootedLabelSupport_map {H : Finset (Fin 67)}
    {f : Fin 13 ↪ Fin 67} (hImage : Finset.univ.map f = H)
    {S : Finset (Fin 67)} (hS : S ⊆ H) :
    (rootedLabelSupport f S).map f = S := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hjx⟩ := Finset.mem_map.mp hx
    exact hjx ▸ (Finset.mem_filter.mp hj).2
  · intro hx
    have hxH : x ∈ H := hS hx
    have hxImage : x ∈ Finset.univ.map f := by rw [hImage]; exact hxH
    obtain ⟨j, hj, hjx⟩ := Finset.mem_map.mp hxImage
    exact Finset.mem_map.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx ▸ hx⟩, hjx⟩

private theorem rootedFiniteContact_eq_physical
    {G : SimpleGraph (Fin 67)}
    {F : SimpleGraph (Fin 13)} {f : Fin 13 ↪ Fin 67}
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (f i) (f j))
    {S : Finset (Fin 67)} (hSmap : (rootedLabelSupport f S).map f = S)
    (i : Fin 13) :
    rootedFiniteRowContacts F (rootedLabelSupport f S) i =
      bareContacts G S (f i) := by
  classical
  have hFilter :
      ((rootedLabelSupport f S).filter (F.Adj i)).map f =
        S.filter (Bare G (f i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hjx⟩ := Finset.mem_map.mp hx
      have hjS : f j ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hAdjij : Bare G (f i) (f j) := (hAdj i j).mp (Finset.mem_filter.mp hj).2
      rw [← hjx]
      exact Finset.mem_filter.mpr ⟨hjx ▸ hjS, hjx ▸ hAdjij⟩
    · intro hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxMapped : x ∈ (rootedLabelSupport f S).map f := by rw [hSmap]; exact hxS
      obtain ⟨j, hj, hjx⟩ := Finset.mem_map.mp hxMapped
      apply Finset.mem_map.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, hjx⟩
      apply (hAdj i j).2
      simpa [hjx] using (Finset.mem_filter.mp hx).2
  unfold rootedFiniteRowContacts bareContacts
  rw [← hFilter, Finset.card_map]

private theorem rootedFiniteOutside_map
    {H : Finset (Fin 67)} {f : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map f = H) {S : Finset (Fin 67)}
    (hSupport : (rootedLabelSupport f S).map f = S) :
    (Finset.univ \ rootedLabelSupport f S).map f = H \ S := by
  rw [Finset.map_sdiff, hImage, hSupport]

private theorem rootedFiniteOutsideErase_map
    {H : Finset (Fin 67)} {f : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map f = H) {S : Finset (Fin 67)}
    (hSupport : (rootedLabelSupport f S).map f = S) (i : Fin 13) :
    ((Finset.univ \ rootedLabelSupport f S).erase i).map f =
      (H \ S).erase (f i) := by
  rw [Finset.map_erase, rootedFiniteOutside_map hImage hSupport]

theorem rooted_actual_feasible_row_passes_finite_test
    {G : SimpleGraph (Fin 67)} {H Y : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} {f : Fin 13 ↪ Fin 67} {i : Fin 13}
    (hImage : Finset.univ.map f = H)
    (hAdj : ∀ a b, F.Adj a b ↔ Bare G (f a) (f b))
    (hiY : f i ∈ Y)
    (hrow : ∃ e : LocalEndpoint.Endpoint G H (ManyHigh.bareRow G (f i)),
      let S := e.J ∩ H
      let R := RankElevenLowIncidence.retained G H e.J (f i)
      RankElevenLowIncidence.Feasible G H Y (f i) S e.J.card ∧
      RankElevenLowIncidence.need G (f i) S e.J.card ≤ R.card ∧
      (∑ j ∈ RankElevenLowIncidence.omitted H S (f i),
        (bareContacts G R j - (2 - bareContacts G S j))) ≤
          4 * S.card - RankElevenLowIncidence.spent G H Y S (f i) e.J.card) :
    ∃ S : Finset (Fin 13), ∃ n : Nat,
      rootedFiniteRawRowTestBool F i S n = true := by
  classical
  obtain ⟨e, hcert⟩ := hrow
  let A := e.J ∩ H
  let S := rootedLabelSupport f A
  let n := e.J.card
  have hA : A ⊆ H := inter_subset_right
  have hSMap : S.map f = A := rootedLabelSupport_map hImage hA
  have hFeas : RankElevenLowIncidence.Feasible G H Y (f i) A n := by
    change RankElevenLowIncidence.Feasible G H Y (f i) (e.J ∩ H) e.J.card
    exact hcert.1
  dsimp [A, n, RankElevenLowIncidence.Feasible,
    RankElevenLowIncidence.spent] at hFeas
  rcases hFeas with ⟨hSub, hIndep, hi, hs, hn, hLost, hGrowth, hSpent⟩
  change A ⊆ H at hSub
  change ∀ a ∈ A, ∀ b ∈ A, ¬Bare G a b at hIndep
  change f i ∉ A at hi
  change A.card ≤ n at hs
  change n = 9 ∨ n = 10 ∨ n = 11 at hn
  change bareContacts G H (f i) ≤ bareContacts G A (f i) + (n - 9) at hLost
  change A.card ≤ bareContacts G A (f i) + 2 * (n - 9) at hGrowth
  let other : Nat := ∑ j ∈ (H \ A).erase (f i), (bareContacts G A j - 2)
  change (A \ Y).card + (6 * n - 47) +
      (bareContacts G A (f i) + RankElevenLowIncidence.need G (f i) A n - 2) +
        other ≤ 4 * A.card at hSpent
  clear hcert
  have hiA : f i ∉ A := hi
  have hiS : i ∉ S := by
    intro hi
    exact hiA (Finset.mem_filter.mp hi).2
  have hCard : S.card = A.card := by rw [← hSMap, Finset.card_map]
  have hContact (j : Fin 13) :
      rootedFiniteRowContacts F S j = bareContacts G A (f j) :=
    rootedFiniteContact_eq_physical hAdj hSMap j
  have hDegree : rootedFiniteRowContacts F Finset.univ i = bareContacts G H (f i) := by
    have hAll : rootedLabelSupport f H = Finset.univ := by
      ext j
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        have hj : f j ∈ Finset.univ.map f :=
          Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
        rw [hImage] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [← hAll]
    exact rootedFiniteContact_eq_physical hAdj
      (rootedLabelSupport_map hImage (Finset.Subset.rfl)) i
  have hOutMap := rootedFiniteOutsideErase_map hImage hSMap i
  have hOtherSum :
      (∑ j ∈ (Finset.univ \ S).erase i,
        (rootedFiniteRowContacts F S j - 2)) =
      (∑ j ∈ (H \ A).erase (f i),
        (bareContacts G A j - 2)) := by
    rw [← hOutMap, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by rw [hContact]
  have hAllSum :
      rootedFiniteOutsideExcess F S =
        (bareContacts G A (f i) - 2) + other := by
    have hiOut : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩
    rw [rootedFiniteOutsideExcess, ← Finset.sum_erase_add (Finset.univ \ S)
      (fun j => rootedFiniteRowContacts F S j - 2) hiOut, hContact, hOtherSum]
    omega
  have hN : n = 9 ∨ n = 10 ∨ n = 11 := hn
  have hContactI := hContact i
  have hCardS : S.card = A.card := hCard
  have hIndepS : F.IsIndepSet S := by
    intro a ha b hb _ hab
    have hfaA : f a ∈ A := (Finset.mem_filter.mp ha).2
    have hfbA : f b ∈ A := (Finset.mem_filter.mp hb).2
    have hbare := (hAdj a b).mp hab
    exact hIndep (f a) hfaA (f b) hfbA hbare
  have hRow : rootedFiniteRawRowTest F i S n := by
    have hSizeLow : 4 ≤ S.card := by
      have hRootCost : 16 - n ≤ bareContacts G A (f i) +
          RankElevenLowIncidence.need G (f i) A n - 2 := by
        unfold RankElevenLowIncidence.need
        rcases hN with hn | hn | hn <;> simp only [hn] <;> omega
      have hFloor : 6 * n - 47 ≥ 7 := by rcases hN with hn | hn | hn <;> omega
      have hPaid : 7 + (16 - n) ≤ 4 * A.card := by
        have hPenalty : 0 ≤ (A \ Y).card := Nat.zero_le _
        have hOther : 0 ≤ ∑ j ∈ (H \ A).erase (f i), bareContacts G A j - 2 := Nat.zero_le _
        omega
      rw [← hCard] at hPaid
      omega
    unfold rootedFiniteRawRowTest
    refine ⟨hSizeLow, ?_, hiS, hN, hIndepS, ?_, ?_, ?_⟩
    · rw [hCard]
      exact hs
    · have hDeg := hLost
      have htLe : bareContacts G A (f i) ≤ bareContacts G H (f i) :=
        card_le_card (filter_subset_filter _ hSub)
      rw [hDegree, hContactI]
      omega
    · rw [hCard, hContactI]
      have htLe : bareContacts G A (f i) ≤ A.card := by
        exact card_le_card (filter_subset _ _)
      omega
    · rw [hCard]
      have hrootEq : (bareContacts G A (f i) +
          RankElevenLowIncidence.need G (f i) A n - 2) =
          (bareContacts G A (f i) - 2) +
            max 0 (18 - n - max 2 (bareContacts G A (f i))) := by
        unfold RankElevenLowIncidence.need
        rcases hN with hn | hn | hn <;> simp only [hn] <;> omega
      have hFull : 6 * n - 47 +
          ((bareContacts G A (f i) - 2) + other) +
          max 0 (18 - n - max 2 (bareContacts G A (f i))) ≤ 4 * A.card := by
        have hSpent' := hSpent
        rw [hrootEq] at hSpent'
        have hSpentReassoc : (A \ Y).card + (6 * n - 47) +
            ((bareContacts G A (f i) - 2) +
              max 0 (18 - n - max 2 (bareContacts G A (f i)))) + other ≤ 4 * A.card := by
          simpa [Nat.add_assoc] using hSpent'
        have hSpentCanonical : (A \ Y).card +
            (6 * n - 47 +
              ((bareContacts G A (f i) - 2) +
                max 0 (18 - n - max 2 (bareContacts G A (f i))) +
                other)) ≤
              4 * A.card := by
          calc
            _ = (A \ Y).card + (6 * n - 47) +
                ((bareContacts G A (f i) - 2) +
                  max 0 (18 - n - max 2 (bareContacts G A (f i)))) +
                other := by ac_rfl
            _ ≤ 4 * A.card := hSpentReassoc
        have hDrop : 6 * n - 47 +
            ((bareContacts G A (f i) - 2) +
              max 0 (18 - n - max 2 (bareContacts G A (f i))) +
              other) ≤
            (A \ Y).card +
              (6 * n - 47 +
                ((bareContacts G A (f i) - 2) +
                  max 0 (18 - n - max 2 (bareContacts G A (f i))) +
                  other)) := by omega
        have hBudget := hDrop.trans hSpentCanonical
        omega
      rw [hAllSum, hContactI]
      omega
  exact ⟨S, n, rootedFiniteRawRowTestBool_eq_true hRow⟩

theorem rooted_projected_grade_nine_rows_pass_finite_tests
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} {f : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map f = H)
    (hAdj : ∀ a b, F.Adj a b ↔ Bare G (f a) (f b))
    (hYImage : Finset.map f (rootedGradeNineLabels G f) =
      H.filter (fun z => bareDegree G z = 9))
    (hRows : rootedActualGradeNineRows G H f) :
    ∀ i ∈ rootedGradeNineLabels G f,
      ∃ S : Finset (Fin 13), ∃ n : Nat,
        rootedFiniteRawRowTestBool F i S n = true := by
  intro i hi
  have hfiY : f i ∈ H.filter (fun z => bareDegree G z = 9) := by
    rw [← hYImage]
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have hActual := hRows i hi
  exact rooted_actual_feasible_row_passes_finite_test hImage hAdj hfiY hActual

#print axioms rootedFiniteRawRowTestBool_eq_true
#print axioms rooted_actual_feasible_row_passes_finite_test
#print axioms rooted_projected_grade_nine_rows_pass_finite_tests

end Erdos151.Order67
