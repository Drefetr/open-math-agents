import Order67ElevenHighThirteenInitial

/-! Marked packing after eight-spoke highs are bare-isolated among the highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Only selected non-eight-spoke highs can pay for the unmarked high crossings. -/
theorem Context.eight_spoke_isolated_marked_cap (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    {u : Fin 67} (hu : u ∈ H \ I) (hu8 : spokes G H u = 8) :
    let A := H.filter (fun v => spokes G H v = 8)
    let K := I ∩ A
    let D := I ∩ (H \ A)
    let Y := (H \ I) \ A
    effective G I + bareContacts G (I \ H) u ≤
      5 * I.card + 3 * K.card + 2 * D.card + 2 + Y.card * min 2 D.card := by
  classical
  let A := H.filter (fun v => spokes G H v = 8)
  let K := I ∩ A
  let D := I ∩ (H \ A)
  let Y := (H \ I) \ A
  let S := I ∩ H
  let U := (H \ I).erase u
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * K.card + 2 * D.card + 2 + Y.card * min 2 D.card
  have huA : u ∈ A := mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hu8⟩
  have hKS : K ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hSD : S \ K = D := by
    ext v
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hPartHigh := card_sdiff_add_card_eq_card hKS
  rw [hSD] at hPartHigh
  have hPartLow := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPartLow
  have hK : (∑ v ∈ K, spokes G H v) = 8 * K.card := by
    calc
      _ = ∑ _v ∈ K, (8 : Nat) := sum_congr rfl fun v hv => (mem_filter.mp (mem_inter.mp hv).2).2
      _ = _ := by simp [Nat.mul_comm]
  have hD : (∑ v ∈ D, spokes G H v) ≤ 7 * D.card := by
    have hEach (v : Fin 67) (hv : v ∈ D) : spokes G H v ≤ 7 := by
      obtain ⟨hvH, hvA⟩ := mem_sdiff.mp (mem_inter.mp hv).2
      have hCap := hSpokes v hvH
      have hNe : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
      omega
    simpa [Nat.mul_comm] using (sum_le_sum (s := D) hEach)
  have hSpokeSum := sum_sdiff (f := fun v => spokes G H v) hKS
  rw [hSD, hK] at hSpokeSum
  have hYU : Y ⊆ U := fun v hv =>
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h.symm ▸ huA), (mem_sdiff.mp hv).1⟩
  have hOnlyD (w : Fin 67) (hw : w ∈ H) : bareContacts G S w ≤ D.card := by
    apply card_le_card
    intro v hv
    obtain ⟨hvS, hwv⟩ := mem_filter.mp hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hvS
    refine mem_inter.mpr ⟨hvI, mem_sdiff.mpr ⟨hvH, ?_⟩⟩
    intro hvA
    have hv8 := (mem_filter.mp hvA).2
    have hvw : Bare G v w := ⟨hwv.1.symm, fun ⟨z, hzv, hzw⟩ => hwv.2 ⟨z, hzw, hzv⟩⟩
    exact hIsolated v hvH hv8 w hw hvw
  have hOmittedEight (w : Fin 67) (hw : w ∈ U \ Y) : bareContacts G S w = 0 := by
    obtain ⟨hwU, hwY⟩ := mem_sdiff.mp hw
    have hwO : w ∈ H \ I := mem_of_mem_erase hwU
    have hwA : w ∈ A := by
      by_contra h
      exact hwY (mem_sdiff.mpr ⟨hwO, h⟩)
    have hEmpty : S.filter (Bare G w) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
      hIsolated w (mem_sdiff.mp hwO).1 (mem_filter.mp hwA).2 v
        (mem_inter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2
    simp [bareContacts, hEmpty]
  have hZero : (∑ v ∈ U \ Y, min 2 (bareContacts G S v)) = 0 := by
    apply sum_eq_zero
    intro v hv
    simp [hOmittedEight v hv]
  have hSplit := sum_sdiff (f := fun v => min 2 (bareContacts G S v)) hYU
  rw [hZero, zero_add] at hSplit
  have hCross : (∑ v ∈ U, min 2 (bareContacts G S v)) ≤ Y.card * min 2 D.card := by
    rw [← hSplit]
    calc
      _ ≤ ∑ _v ∈ Y, min 2 D.card := sum_le_sum fun v hv =>
        min_le_min_left _ (hOnlyD v (mem_sdiff.mp (mem_sdiff.mp hv).1).1)
      _ = _ := by simp
  have hBalance :
      (∑ v ∈ U, (2 - bareContacts G S v)) + (∑ v ∈ U, min 2 (bareContacts G S v)) = 2 * U.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ U, (2 : Nat) := sum_congr rfl fun v _ => by omega
      _ = _ := by simp [Nat.mul_comm]
  have hUSize : U.card + 1 = (H \ I).card := by
    have hErase := card_erase_of_mem hu
    have hPos := card_pos.mpr ⟨u, hu⟩
    change U.card = (H \ I).card - 1 at hErase
    omega
  have hMarked := c.marked_spoke_budget hI hu
  change effective G I + bareContacts G (I \ H) u + (∑ v ∈ U, (2 - bareContacts G S v)) ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
  omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.eight_spoke_isolated_marked_cap
