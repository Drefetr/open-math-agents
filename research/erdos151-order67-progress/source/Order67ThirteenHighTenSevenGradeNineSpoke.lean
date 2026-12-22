import Order67ThirteenHighTenSpokesSevenClose
import Order67PrivateGroups

/-!
# Thirteen highs at independence ten: no `(7,9)` high when all grades are at most nine

If every high has bare degree at most nine, then no high can have both seven low
bare spokes and bare degree nine.  Its full bare neighbourhood is an independent
nine-set whose effective sum is at most `7*5 + 2*9 - 7 = 46`, so it is not local;
any ten successor keeps at least six of the seven low spokes, has at most four
highs, bare sum at most `4*9 + 6*5 = 66`, and excess at least `6 - 2 = 4`, hence
effective sum at most `62`, below the local ten floor `63`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two
  ordinaryContacts fiber_card_le_two)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Under a global bare-degree bound of nine, no high has both seven low bare
spokes and bare degree nine. -/
theorem thirteen_ten_seven_spoke_grade_nine_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (_hu : u ∈ H) (hc : spokes G H u = 7) (hb : bareDegree G u = 9) :
    False := by
  classical
  let A := univ.filter (Bare G u)
  have hA9 : A.card = 9 := by simpa [A, bareDegree] using hb
  have hAind : G.IsIndepSet A := by
    intro x hx y hy hxy hAdj
    have hbx : Bare G u x := (mem_filter.mp hx).2
    have hby : Bare G u y := (mem_filter.mp hy).2
    exact hbx.2 ⟨y, hby.1.symm, hAdj.symm⟩
  have huNA : u ∉ A := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hContacts2 : bareContacts G H u = 2 := by omega
  have hAhigh : (A ∩ H).card = bareContacts G H u := by
    change ((univ.filter (Bare G u)) ∩ H).card = (H.filter (Bare G u)).card
    congr 1
    ext x
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    tauto
  have hAlow : (A \ H).card = spokes G H u := by
    change ((univ.filter (Bare G u)) \ H).card = ((lows H).filter (Bare G u)).card
    congr 1
    ext x
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, lows]
    tauto
  have hAwidth : (A ∩ H).card = 2 := by rw [hAhigh, hContacts2]
  -- bare sum over `A`
  have hBA : (∑ v ∈ A, bareDegree G v) ≤ 53 := by
    have hHighSum : (∑ v ∈ A ∩ H, bareDegree G v) ≤ 9 * (A ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := A ∩ H) (fun v hv => hB v (mem_inter.mp hv).2)
    have hLowSum : (∑ v ∈ A \ H, bareDegree G v) ≤ 5 * (A \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := A \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    have hCut := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    omega
  have hContactsA : bareContacts G A u = 9 := by
    change (A.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2), hA9]
  -- `A` is not ordinary local
  have hSumEqA : effective G A + (∑ z ∈ univ \ A, (bareContacts G A z - 2)) =
      ∑ v ∈ A, bareDegree G v := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    change (∑ v ∈ A, bareDegree G v) = effective G A +
      ∑ z ∈ univ \ A, (bareContacts G A z - 2) at hRaw
    exact hRaw.symm
  have hexA : 7 ≤ ∑ z ∈ univ \ A, (bareContacts G A z - 2) := by
    have hCharge := single_le_sum (s := univ \ A) (f := fun z => bareContacts G A z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huNA⟩)
    omega
  have hEffA : effective G A ≤ 46 := by omega
  have hNotLocalA : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hAind hLoc hA9
    have h52 : 52 ≤ 46 := le_trans hFloor hEffA
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hAind hNotLocalA
  have hK10 : K.card = 10 := by rw [hStep.size, hA9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 4 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  -- `K` keeps at least six of the seven low spokes
  have hsubK : (A \ H) ∩ K ⊆ (K \ H).filter (Bare G u) := by
    intro z hz
    obtain ⟨hzA, hzK⟩ := mem_inter.mp hz
    obtain ⟨hzA', hzH'⟩ := mem_sdiff.mp hzA
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, hzH'⟩, (mem_filter.mp hzA').2⟩
  have hlost : ((A \ H) \ K).card ≤ 1 := by
    have hsub2 : (A \ H) \ K ⊆ A \ K := by
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hz).1).1, (mem_sdiff.mp hz).2⟩
    exact (card_le_card hsub2).trans hStep.lost
  have hK6 : 6 ≤ ((K \ H).filter (Bare G u)).card := by
    have hpart := card_sdiff_add_card_inter (A \ H) K
    have hinter : ((A \ H) ∩ K).card ≤ ((K \ H).filter (Bare G u)).card :=
      card_le_card hsubK
    rw [hAlow, hc] at hpart
    omega
  have hRetainK : 6 ≤ bareContacts G K u := by
    have hsub2 : (K \ H).filter (Bare G u) ⊆ K.filter (Bare G u) := fun z hz =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    simpa [bareContacts] using hK6.trans (card_le_card hsub2)
  have huK : u ∉ K := by
    intro huK
    obtain ⟨c, hc'⟩ := card_pos.mp (show 0 < ((K \ H).filter (Bare G u)).card by omega)
    have hcK : c ∈ K := (mem_sdiff.mp (mem_filter.mp hc').1).1
    have hBare : Bare G u c := (mem_filter.mp hc').2
    exact hK huK hcK hBare.1.ne hBare.1
  -- bare sum over `K`
  have hBK : (∑ v ∈ K, bareDegree G v) ≤ 66 := by
    have hHighSum : (∑ v ∈ K ∩ H, bareDegree G v) ≤ 9 * (K ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K ∩ H) (fun v hv => hB v (mem_inter.mp hv).2)
    have hLowSum : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
      rw [card_sdiff_add_card_inter]; exact hK10
    omega
  have hSumEqK : effective G K + (∑ z ∈ univ \ K, (bareContacts G K z - 2)) =
      ∑ v ∈ K, bareDegree G v := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ v ∈ K, bareDegree G v) = effective G K +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hRaw
    exact hRaw.symm
  have hexK : 4 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have hCharge := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huK⟩)
    omega
  have hEffK : effective G K ≤ 62 := by omega
  have h63 : 63 ≤ 62 := le_trans hFloorK hEffK
  omega

#print axioms thirteen_ten_seven_spoke_grade_nine_impossible

open Classical in
/-- Under a global bare-degree bound of nine, a seven-spoke high has at most one
bare high neighbour. -/
theorem thirteen_ten_seven_spoke_contacts_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hc : spokes G H u = 7) :
    bareContacts G H u ≤ 1 := by
  by_contra! hLarge
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hb : bareDegree G u = 9 := by
    have hb9 := hB u hu
    omega
  exact thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hB hu hc hb

#print axioms thirteen_ten_seven_spoke_contacts_le_one

open Classical in
/-- Under a global bare-degree bound of nine, a seven-spoke high has bare degree at
most eight. -/
theorem thirteen_ten_seven_spoke_grade_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hc : spokes G H u = 7) :
    bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hb : bareDegree G u = 9 := by
    have := hB u hu
    omega
  exact thirteen_ten_seven_spoke_grade_nine_impossible hG hNo14 hAlpha hLow hB hu hc hb

#print axioms thirteen_ten_seven_spoke_grade_le_eight

end

end Erdos151.Order67.ElevenHighThirteen
