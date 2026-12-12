import Order67BarePacking

/-!
Width-free accounting for independent sets, with all slack terms retained.

Draft against Drefetr/open-math-agents at c5b47f189836fe3d2da5a34bb615e69c75ae8f13.
This strengthens the counting step in effective_sum_add_low_contacts_to_highs_le.
All ambient bare edges are taken in G. The subset H may be any set of vertices.
The rank-twelve corollaries only need an effective floor, a partition, the
degree cap on the selected lows and the spoke cap on the selected highs.
-/
namespace Erdos151.Order67.TerminalIdentity

open Finset SimpleGraph
open scoped Classical

variable {n b : ℕ} {G : SimpleGraph (Fin n)} {J H : Finset (Fin n)}

noncomputable def credit (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) : ℕ :=
  ∑ y ∈ univ \ J, min (bareContacts G J y) 2

noncomputable def slack (G : SimpleGraph (Fin n)) (H J : Finset (Fin n)) (b : ℕ) : ℕ :=
  (∑ x ∈ J \ H, (b - bareDegree G x)) +
  (∑ y ∈ (univ \ H) \ J, (bareContacts G J y - 2)) +
  (∑ y ∈ H \ J, (2 - bareContacts G J y))

/-- Selected lows have no contacts with selected highs. -/
theorem selected_low_contacts (hJ : G.IsIndepSet J) (H : Finset (Fin n)) :
    (∑ l ∈ J \ H, bareContacts G H l) = ∑ y ∈ H \ J, bareContacts G (J \ H) y := by
  rw [sum_bareContacts_comm]
  have hZero (x : Fin n) (hx : x ∈ H ∩ J) : bareContacts G (J \ H) x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hlL, hxl⟩ := mem_filter.mp hl
    exact hJ (mem_inter.mp hx).2 (mem_sdiff.mp hlL).1 hxl.1.ne hxl.1
  have h := sum_sdiff (f := bareContacts G (J \ H)) (show H ∩ J ⊆ H from inter_subset_left)
  rw [sdiff_inter_self_left, sum_eq_zero hZero, add_zero] at h
  exact h.symm

private theorem selected_high_degree_split (hJ : G.IsIndepSet J) :
    (∑ x ∈ J ∩ H, bareDegree G x) =
      (∑ x ∈ J ∩ H, bareContacts G (univ \ H) x) +
      ∑ y ∈ H \ J, bareContacts G (J ∩ H) y := by
  have hPoint (x : Fin n) (hx : x ∈ J ∩ H) :
      bareDegree G x = bareContacts G (univ \ H) x + bareContacts G (H \ J) x := by
    have hPartition := bareContacts_partition (G := G) (I := (univ : Finset (Fin n))) (H := H) x
    rw [univ_inter] at hPartition
    change bareContacts G (univ \ H) x + bareContacts G H x = bareDegree G x at hPartition
    have hHigh : H.filter (Bare G x) = (H \ J).filter (Bare G x) := by
      apply Subset.antisymm _ (filter_subset_filter _ sdiff_subset)
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,fun hyJ => hJ (mem_inter.mp hx).1 hyJ hxy.1.ne hxy.1⟩,hxy⟩
    have he : bareContacts G H x = bareContacts G (H \ J) x := congrArg Finset.card hHigh
    rw [he] at hPartition
    exact hPartition.symm
  rw [sum_congr rfl hPoint, sum_add_distrib, sum_bareContacts_comm (J ∩ H) (H \ J)]

/-- Exact high-low balance before eliminating the selected width. -/
theorem balance (hJ : G.IsIndepSet J) (hB : ∀ l ∈ J \ H, bareDegree G l ≤ b) :
    credit G J + (∑ l ∈ J \ H, bareContacts G H l) + slack G H J b =
      b * (J \ H).card + (∑ x ∈ J ∩ H, bareContacts G (univ \ H) x) +
      2 * (H \ J).card := by
  have hPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left, selected_high_degree_split (H := H) hJ,
      bareDegree_sum_eq_effective_add_excess hJ] at hPart
  have hAtoms (x : Fin n) (hx : x ∈ J \ H) :
      bareDegree G x + (b - bareDegree G x) = b := Nat.add_sub_of_le (hB x hx)
  have hLow := sum_congr (s₁ := J \ H) rfl hAtoms
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm _ b] at hLow
  have hCross := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) J (H \ J)
  have hRows : (∑ y ∈ H \ J, bareContacts G J y) =
      (∑ y ∈ H \ J, bareContacts G (J \ H) y) +
      (∑ y ∈ H \ J, bareContacts G (J ∩ H) y) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => (bareContacts_partition (G := G) (I := J) (H := H) y).symm
  rw [hRows] at hCross
  have hSub : H \ J ⊆ univ \ J := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩
  have hRest : (univ \ J) \ (H \ J) = (univ \ H) \ J := by
    ext v
    simp only [mem_sdiff, mem_univ]
    tauto
  have hEx := sum_sdiff (f := fun y => bareContacts G J y - 2) hSub
  rw [hRest] at hEx
  rw [selected_low_contacts hJ H]
  unfold credit slack
  omega

/-- A spoke is worth one unit above the threshold b+2. No selected width
appears on the right. All natural subtractions have their intended signs. -/
theorem threshold_balance (hJ : G.IsIndepSet J) (hB : ∀ l ∈ J \ H, bareDegree G l ≤ b) :
    credit G J + (∑ l ∈ J \ H, bareContacts G H l) + slack G H J b +
      (∑ x ∈ J ∩ H, (b + 2 - bareContacts G (univ \ H) x)) =
    b * J.card + 2 * H.card +
      (∑ x ∈ J ∩ H, (bareContacts G (univ \ H) x - (b + 2))) := by
  have hAt (x : Fin n) (_ : x ∈ J ∩ H) :
      bareContacts G (univ \ H) x + (b + 2 - bareContacts G (univ \ H) x) =
      b + 2 + (bareContacts G (univ \ H) x - (b + 2)) := by omega
  have hSum := sum_congr (s₁ := J ∩ H) rfl hAt
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm _ (b + 2), Nat.add_mul] at hSum
  have hj := congrArg (fun k => b * k) (card_sdiff_add_card_inter J H)
  have hh := card_sdiff_add_card_inter H J
  rw [inter_comm H J] at hh
  simp only [Nat.mul_add] at hj
  rw [balance hJ hB]
  omega

/-- For a twelve-set with a 5/8 cap and thirteen highs, the entire budget
is two units plus the selected marks. Each selected low contact is counted,
even if its high endpoint is not used as a root. -/
theorem twelve (hJ : G.IsIndepSet J) (hB : ∀ l ∈ J \ H, bareDegree G l ≤ 5)
    (h8 : ∀ x ∈ J ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hH : H.card = 13) (h12 : J.card = 12) (hf : 84 ≤ credit G J) :
    (credit G J - 84) + (∑ l ∈ J \ H, bareContacts G H l) + slack G H J 5 +
      (∑ x ∈ J ∩ H, (7 - bareContacts G (univ \ H) x)) =
    2 + (J ∩ H.filter (fun x => bareContacts G (univ \ H) x = 8)).card := by
  have hs := threshold_balance hJ hB
  have he (x : Fin n) (hx : x ∈ J ∩ H) :
      bareContacts G (univ \ H) x - (5 + 2) =
        if bareContacts G (univ \ H) x = 8 then 1 else 0 := by
    have hc := h8 x hx
    split <;> omega
  have hF : (J ∩ H).filter (fun x => bareContacts G (univ \ H) x = 8) =
      J ∩ H.filter (fun x => bareContacts G (univ \ H) x = 8) := by
    ext v
    simp only [mem_filter, mem_inter, and_assoc]
  rw [sum_congr rfl he, ← sum_filter, hF, sum_const, smul_eq_mul, mul_one,
      h12, hH] at hs
  change credit G J + (∑ l ∈ J \ H, bareContacts G H l) + slack G H J 5 +
      (∑ x ∈ J ∩ H, (7 - bareContacts G (univ \ H) x)) =
    86 + (J ∩ H.filter (fun x => bareContacts G (univ \ H) x = 8)).card at hs
  omega

/-- Removing the five original contacts leaves one overlap unit at four
selected marks and two at five. The off-root costs are grouped by high. -/
theorem rooted (hJ : G.IsIndepSet J) (hB : ∀ l ∈ J \ H, bareDegree G l ≤ 5)
    (h8 : ∀ x ∈ J ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hH : H.card = 13) (h12 : J.card = 12) (hf : 84 ≤ credit G J)
    {u : Fin n} (hu : u ∈ H \ J) (hR : bareContacts G (J \ H) u = 5) :
    3 + (credit G J - 84) + (∑ y ∈ (H \ J).erase u, bareContacts G (J \ H) y) +
      slack G H J 5 + (∑ x ∈ J ∩ H, (7 - bareContacts G (univ \ H) x)) =
    (J ∩ H.filter (fun x => bareContacts G (univ \ H) x = 8)).card := by
  have hs := twelve hJ hB h8 hH h12 hf
  rw [selected_low_contacts hJ H, ← sum_erase_add _ (bareContacts G (J \ H)) hu, hR] at hs
  omega

/-- At four selected marks any other omitted mark w consumes the unique
remaining unit. It must have a selected high neighbour, all selected lows
are of maximal degree, and no other omitted high can meet a selected low. -/
theorem four_saturated (hJ : G.IsIndepSet J) (hB : ∀ l ∈ J \ H, bareDegree G l ≤ 5)
    (h8 : ∀ x ∈ J ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hH : H.card = 13) (h12 : J.card = 12) (hf : 84 ≤ credit G J)
    {u w : Fin n} (hu : u ∈ H \ J) (hR : bareContacts G (J \ H) u = 5)
    (h4 : (J ∩ H.filter (fun x => bareContacts G (univ \ H) x = 8)).card = 4)
    (hw : w ∈ (H \ J).erase u) (hw1 : bareContacts G H w ≤ 1) :
    credit G J = 84 ∧ bareContacts G (J ∩ H) w = 1 ∧ bareContacts G (J \ H) w ≤ 1 ∧
    (∀ l ∈ J \ H, bareDegree G l = 5) ∧
    (∀ y ∈ (univ \ H) \ J, bareContacts G J y ≤ 2) ∧
    (∀ y ∈ ((H \ J).erase u).erase w,
      bareContacts G (J \ H) y = 0 ∧ 2 ≤ bareContacts G (J ∩ H) y) := by
  have hs := rooted hJ hB h8 hH h12 hf hu hR
  rw [h4] at hs
  unfold slack at hs
  have hwO := (mem_erase.mp hw).2
  have hwS : bareContacts G (J ∩ H) w ≤ bareContacts G H w :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  have hwp := bareContacts_partition (G := G) (I := J) (H := H) w
  have hEr := sum_erase_add _ (bareContacts G (J \ H)) hw
  have hSh := sum_erase_add _ (fun y => 2 - bareContacts G J y) hwO
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro l hl
    have h := single_le_sum (f := fun x => 5 - bareDegree G x) (fun _ _ => Nat.zero_le _) hl
    have hCap := hB l hl
    omega
  · intro y hy
    have h := single_le_sum (f := fun z => bareContacts G J z - 2) (fun _ _ => Nat.zero_le _) hy
    omega
  · intro y hy
    have h := single_le_sum (f := bareContacts G (J \ H)) (fun _ _ => Nat.zero_le _) hy
    have hyO : y ∈ (H \ J).erase w :=
      mem_erase.mpr ⟨(mem_erase.mp hy).1, (mem_erase.mp (mem_erase.mp hy).2).2⟩
    have hh := single_le_sum (f := fun z => 2 - bareContacts G J z) (fun _ _ => Nat.zero_le _) hyO
    have hp := bareContacts_partition (G := G) (I := J) (H := H) y
    constructor <;> omega

#print axioms selected_low_contacts
#print axioms balance
#print axioms threshold_balance
#print axioms twelve
#print axioms rooted
#print axioms four_saturated

end Erdos151.Order67.TerminalIdentity
