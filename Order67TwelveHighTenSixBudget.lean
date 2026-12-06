import Order67TwelveHighTenInitial
import Order67ElevenHighTenSixBranch

/-! Maximum-ten budgets when the high vertices have at most six bare low neighbors. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective ten_bare_sum_cap_of_low_grades
  ten_centered_bare_sum_lower low_bare_contacts_after_enlargement)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop where
  many : ManyHigh.Context G H
  twelve : H.card = 12
  ten : G.indepNum = 10

open Classical in
theorem Context.local_ten_floor (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) : 63 ≤ effective G I :=
  effective_floor_at_local_ten c.many.fourFree c.many.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans c.ten.symm)) hI10

noncomputable def spokeDeficit (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67))
    (s : Nat) : Nat :=
  ∑ v ∈ I ∩ H, (s - spokes G H v)

open Classical in
theorem Context.marked_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    {s : Nat} (hSpokes : ∀ v ∈ H, spokes G H v ≤ s) (hS7 : s ≤ 7)
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + (7 - s) * (I ∩ H).card +
      spokeDeficit G H I s + markedShortage G H I u ≤ 5 * I.card + 24 := by
  have hMark := c.many.marked_budget hI hu
  rw [c.twelve] at hMark
  unfold ManyHigh.spokeDeficit at hMark
  have hLoss : (∑ v ∈ I ∩ H, (8 - spokes G H v)) =
      (8 - s) * (I ∩ H).card + spokeDeficit G H I s := by
    unfold spokeDeficit
    calc
      _ = ∑ v ∈ I ∩ H, ((8 - s) + (s - spokes G H v)) := sum_congr rfl fun v hv => by
        have := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm ((I ∩ H).card)]
  rw [hLoss] at hMark
  have hEq : 8 - s = 1 + (7 - s) := by omega
  rw [hEq, Nat.add_mul, Nat.one_mul] at hMark
  omega

open Classical in
theorem Context.marked_ten_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    {s : Nat} (hSpokes : ∀ v ∈ H, spokes G H v ≤ s) (hS7 : s ≤ 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H \ I) :
    63 + bareContacts G (I \ H) u + (7 - s) * (I ∩ H).card +
      spokeDeficit G H I s + markedShortage G H I u ≤ 74 := by
  have hMark := c.marked_budget hSpokes hS7 hI hu
  have hFloor := c.local_ten_floor hI hI10
  omega

open Classical in
theorem Context.five_grade_le_nine (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) (u : Fin 67) : bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hMax := (bare_degree_le_independence_number G u).trans c.ten.le
  have hGrade : bareDegree G u = 10 := by omega
  have hu : u ∈ H := by
    by_contra hOut
    have := c.many.lowGrade u hOut
    omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hGrade
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u :=
    (bare_row_cut (G := G) (H := H) u).1
  have hCount := card_sdiff_add_card_inter B H
  have hCap := c.marked_ten_budget hSpokes (by decide) hB hB10 (mem_sdiff.mpr ⟨hu, huB⟩)
  have hSpoke := hSpokes u hu
  have hLowRow : bareContacts G (B \ H) u = (B \ H).card := by
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr]
    exact fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2
  omega

open Classical in
theorem Context.five_ten_width (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    4 ≤ (I ∩ H).card ∧ (I ∩ H).card ≤ 5 := by
  have hFloor := c.local_ten_floor hI hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
    (fun v _ => c.five_grade_le_nine hSpokes v)
  have hPart := card_sdiff_add_card_inter I H
  have hHpart := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hHpart
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (H \ I).card by
    have ht := card_le_card (show I ∩ H ⊆ I from inter_subset_left)
    omega)
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 hu
  omega

open Classical in
theorem Context.five_no_ten_retaining_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H \ I) (hKeep : 8 ≤ bareContacts G I u) : False := by
  obtain ⟨hLower, hUpper⟩ := c.five_ten_width hSpokes hI hI10
  by_cases hWidth : (I ∩ H).card = 4
  · have hPart := card_sdiff_add_card_inter I H
    have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) c.many.lowGrade
      (fun v _ => c.five_grade_le_nine hSpokes v)
    have hRaw := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
      hI hI10 (mem_sdiff.mp hu).2 hKeep
    omega
  · have hPartition := bareContacts_partition (G := G) (I := I) (H := H) u
    have hContacts := card_filter_le (s := I ∩ H) (p := Bare G u)
    change bareContacts G (I ∩ H) u ≤ (I ∩ H).card at hContacts
    have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 hu
    omega

open Classical in
theorem Context.five_grade_nine_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5) {u : Fin 67} (hu : u ∈ H)
    (hNine : bareDegree G u = 9) :
    OrdinaryLocal G (bareRow G u) ∧ (∀ v, G.Adj u v → Bare G u v) := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hNine
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBContacts : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    have hAll (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
    rw [filter_eq_self.mpr hAll, hB9]
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hJ10 := hStep.size
    rw [hB9] at hJ10
    have hKeep : bareContacts G B u - 1 ≤ bareContacts G J u := by
      simpa using low_bare_contacts_after_enlargement (H := ∅) u hStep
    have hPos : 0 < bareContacts G J u := by omega
    have huJ : u ∉ J := by
      intro hU
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (J.filter (Bare G u)).card from hPos)
      exact (hJ hU (mem_filter.mp hv).1 (mem_filter.mp hv).2.1.ne) (mem_filter.mp hv).2.1
    exact c.five_no_ten_retaining_eight hSpokes hJ hJ10 (mem_sdiff.mpr ⟨hu, huJ⟩) (by omega)
  refine ⟨hLocal, ?_⟩
  intro v hv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ w ∈ B, ¬G.Adj v w := by
    intro w hw hEdge
    have hBare := (mem_filter.mp hw).2
    exact hBare.2 ⟨v, hv.symm, hEdge⟩
  obtain ⟨w, hw, hEdge⟩ := hLocal.1 v hvB
  exact hMiss w hw hEdge

#print axioms Context.five_no_ten_retaining_eight
#print axioms Context.five_grade_nine_pure

end Erdos151.Order67.TwelveHighTen
