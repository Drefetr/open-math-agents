import Order67BarePacking
import Order67PrivateGroups
import Order67SaturatedTerminalLowWitnesses

/-! The ordinary packing allowance for excess at a local terminal. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- At a local terminal, bare excess, ordinary degree deficits below
thirteen, and the one-contact capacity saved at pure anchors fit the
same ordinary degree budget. -/
theorem ordinary_local_deficit_private_excess_bound
    {n : Nat} {G : SimpleGraph (Fin n)} {I P : Finset (Fin n)}
    (hK4 : G.CliqueFree 4) (hInd : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hP : P ⊆ I) (hPure : ∀ v ∈ P, ∀ z, G.Adj v z → Bare G v z)
    (hDegree : ∀ v ∈ I, G.degree v ≤ 13) :
    2 * n + (∑ v ∈ I, (13 - G.degree v)) + P.card +
      (∑ z ∈ univ \ I, (bareContacts G I z - 2)) ≤ 17 * I.card := by
  classical
  have hCap := ordinary_private_budget_of_local hK4 hLocal hP hPure
  have hRaw := ordinary_private_card_add_degree_sum hInd hLocal.1
  have hExcess :
      (∑ z ∈ univ \ I, (bareContacts G I z - 2)) ≤
        ∑ z ∈ univ \ I, ((I.filter (G.Adj z)).card - 2) := by
    apply sum_le_sum
    intro z _
    apply Nat.sub_le_sub_right
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hDef :
      (∑ v ∈ I, G.degree v) + (∑ v ∈ I, (13 - G.degree v)) = 13 * I.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ I, (13 : Nat) := sum_congr rfl fun v hv =>
        Nat.add_sub_of_le (hDegree v hv)
      _ = _ := by simp [Nat.mul_comm]
  have hSize : I.card ≤ n := by simpa using card_le_univ I
  omega

open Classical in
/-- A pure grade ten spends four units from the ordinary allowance, and
a pure grade nine spends five. Other anchors still have nonnegative cost. -/
theorem ordinary_local_pure_ten_nine_excess_bound
    {n : Nat} {G : SimpleGraph (Fin n)} {I D R : Finset (Fin n)}
    (hK4 : G.CliqueFree 4) (hInd : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hD : D ⊆ I) (hR : R ⊆ I)
    (hPure : ∀ v ∈ D ∪ R, ∀ z, G.Adj v z → Bare G v z)
    (hDGrade : ∀ z ∈ D, bareDegree G z = 10)
    (hRGrade : ∀ z ∈ R, bareDegree G z = 9)
    (hDegree : ∀ v ∈ I, G.degree v ≤ 13) :
    2 * n + 4 * D.card + 5 * R.card +
      (∑ z ∈ univ \ I, (bareContacts G I z - 2)) ≤ 17 * I.card := by
  classical
  let P := D ∪ R
  have hSub : P ⊆ I := union_subset hD hR
  have hOrd := ordinary_local_deficit_private_excess_bound hK4 hInd hLocal hSub hPure hDegree
  have hDis : Disjoint D R := Finset.disjoint_left.mpr (by
    intro z hzD hzR
    have h1 := hDGrade z hzD
    have h2 := hRGrade z hzR
    omega)
  have hPureDegree (v : Fin n) (hv : v ∈ P) : G.degree v = bareDegree G v := by
    rw [← G.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext z
    simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨hPure v hv z, And.left⟩
  have hRawD : (∑ v ∈ D, (13 - G.degree v)) = 3 * D.card := by
    calc
      _ = ∑ _v ∈ D, (3 : Nat) := by
        apply sum_congr rfl
        intro v hv
        rw [hPureDegree v (mem_union_left _ hv), hDGrade v hv]
      _ = _ := by simp [Nat.mul_comm]
  have hRawR : (∑ v ∈ R, (13 - G.degree v)) = 4 * R.card := by
    calc
      _ = ∑ _v ∈ R, (4 : Nat) := by
        apply sum_congr rfl
        intro v hv
        rw [hPureDegree v (mem_union_right _ hv), hRGrade v hv]
      _ = _ := by simp [Nat.mul_comm]
  have hPaid := sum_le_sum_of_subset_of_nonneg (f := fun v => 13 - G.degree v) hSub
    (fun _ _ _ => Nat.zero_le _)
  change (∑ v ∈ D ∪ R, (13 - G.degree v)) ≤ _ at hPaid
  rw [sum_union hDis, hRawD, hRawR] at hPaid
  have hSize : P.card = D.card + R.card := card_union_of_disjoint hDis
  omega

open Classical in
/-- The ordinary allowance bounds the combined charges for selected types,
the center, high crossings, and omitted and retained low witnesses. -/
theorem ordinary_local_pure_ten_nine_retained_low_excess_bound
    {n : Nat} {G : SimpleGraph (Fin n)} {I H D R : Finset (Fin n)} {center : Fin n}
    (hK4 : G.CliqueFree 4) (hInd : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hD : D ⊆ I) (hR : R ⊆ I)
    (hPure : ∀ v ∈ D ∪ R, ∀ z, G.Adj v z → Bare G v z)
    (hDGrade : ∀ z ∈ D, bareDegree G z = 10)
    (hRGrade : ∀ z ∈ R, bareDegree G z = 9)
    (hDegree : ∀ v ∈ I, G.degree v ≤ 13)
    (hCenterH : center ∈ H) (hCenterOut : center ∉ I) :
    let U := (H \ I).erase center
    let saturated := U.filter fun z => 2 ≤ bareContacts G (I ∩ H) z
    2 * n + 4 * D.card + 5 * R.card + (bareContacts G I center - 2) +
      (∑ z ∈ U, (bareContacts G (I ∩ H) z - 2)) +
      (∑ z ∈ (univ \ H) \ I, (bareContacts G I z - 2)) +
      (∑ l ∈ I \ H, bareContacts G saturated l) ≤ 17 * I.card := by
  have hOrd := ordinary_local_pure_ten_nine_excess_bound hK4 hInd hLocal
    hD hR hPure hDGrade hRGrade hDegree
  have hPart := terminal_excess_with_retained_low_charges hInd hCenterH hCenterOut
  dsimp only at hPart ⊢
  omega

end Erdos151.Order67
