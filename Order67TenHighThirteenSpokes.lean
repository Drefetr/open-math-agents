import Order67TenHighThirteenRigidity

/-! Marked deficit and shortage ledger for the ten-high, rank-thirteen case. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Chosen high vertices can supply at most four high contacts per
unit of shortfall from ten spokes. -/
theorem Context.thirteen_peer_demand (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 10)
    {S U : Finset (Fin 67)} (hSH : S ⊆ H) (hUH : U ⊆ H) :
    2 * U.card ≤ 4 * (∑ v ∈ S, (10 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 4 * (10 - spokes G H x) := by
    have hxH := hSH hx
    have hCap := hSpokes x hxH
    by_cases hTen : spokes G H x = 10
    · have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [filter_false_of_mem (fun y hy hb =>
          c.thirteen_ten_spokes_no_high hAlpha hSpokes hxH hy hTen hb), card_empty]
      have hSub : bareContacts G U x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hUH)
      omega
    · have hGrade := (bare_degree_le_independence_number G x).trans_eq hAlpha
      have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
        simpa [bareDegree, bareContacts, spokes, lows] using
          (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
      have hSub : bareContacts G U x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hUH)
      omega
  have hCross := sum_le_sum (s := S) hEach
  rw [sum_bareContacts_comm, ← mul_sum] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hNeeded
  omega

open Classical in
/-- A terminal obtained from ten bare lows fails at ranks eleven to thirteen. -/
theorem Context.thirteen_low_ten_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 10)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 10) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 3) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 13) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain (by omega)
    (s := 10) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hRetain : 10 - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hCLow (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
  have hContact : 10 - m ≤ bareContacts G (I \ H) u :=
    hRetain.trans (card_le_card hSub)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  let S := I ∩ H
  let U := (H \ I).erase u
  change S.card ≤ 2 * m at hWidth
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 10 at hHigh
  have hUCard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huOut]
    have hPos : 0 < (H \ I).card := card_pos.mpr ⟨u, huOut⟩
    omega
  have hDef :
      (∑ v ∈ S, spokes G H v) + (∑ v ∈ S, (10 - spokes G H v)) = 10 * S.card := by
    rw [← sum_add_distrib]
    calc
      (∑ v ∈ S, (spokes G H v + (10 - spokes G H v))) = ∑ _v ∈ S, (10 : Nat) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = 10 * S.card := by simp [Nat.mul_comm]
  have hFull := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ U, (2 - bareContacts G S v)) ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hFull
  have hSpokeCap : (∑ v ∈ S, spokes G H v) ≤ 10 * S.card := by omega
  have hDemand := c.thirteen_peer_demand hAlpha hSpokes (S := S) (U := U)
    inter_subset_right ((erase_subset _ _).trans sdiff_subset)
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hDefZero : (∑ v ∈ S, (10 - spokes G H v)) = 0 := by omega
    have hEach (v : Fin 67) (hv : v ∈ S) : spokes G H v = 10 := by
      have hTerm := single_le_sum (f := fun x => 10 - spokes G H x)
        (fun _ _ => Nat.zero_le _) hv
      have h := hSpokes v (mem_inter.mp hv).2
      omega
    have hTight := c.retained_raw_budget hOld hI hChain (by omega) (s := 10)
      (fun v hv => (c.thirteen_ten_spokes_grade hAlpha hSpokes
        (mem_inter.mp hv).2 (hEach v hv)).le)
    omega
  · simp [rankFloor] at hFloor
    omega

open Classical in
/-- Every high has at most nine bare low neighbors. -/
theorem Context.thirteen_spokes_nine (c : Context G H) (hAlpha : G.indepNum = 13) :
    ∀ v ∈ H, spokes G H v ≤ 9 := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 10 := by
    have h := c.spokes_three_below hAlpha rfl hv
    omega
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 10 := by change spokes G H u = 10; have h := hSpokes u hu; omega
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hInd
    have hCap := c.low_raw_cap hCLow
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hInd hLocal hC
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hm : 1 ≤ m ∧ m ≤ 3 := by
    constructor
    · by_contra! h
      have hm0 : m = 0 := by omega
      subst m
      cases hChain
      exact hNot hLocal
    · omega
  exact c.thirteen_low_ten_nonlocal hAlpha hSpokes hu hC hCLow hOld hI hChain hm hLocal

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_spokes_nine
