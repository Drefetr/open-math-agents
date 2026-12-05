import Order67TwelveHighTenSevenMate

/-! A degree-ten hub forces a unique seven-spoke high and saturates its bare ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_grade_ten_profile_if_seven_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {u v : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10)
    (hv : v ∈ H) (hv7 : spokes G H v = 7) :
    let I := univ.filter (Bare G u)
    let S := I ∩ H
    (∀ w ∈ H, spokes G H w = 7 → w = v) ∧
      (∀ w ∈ S, spokes G H w = 6) ∧
      bareContacts G S v = 1 ∧
      (∀ w ∈ (H \ I).erase u, w ≠ v → 2 ≤ bareContacts G S w) ∧
      spokes G H u ≤ 4 := by
  dsimp only
  let I := univ.filter (Bare G u)
  let S := I ∩ H
  let W := (H \ I).erase u
  let M := H.filter (fun w => spokes G H w = 7)
  let D := fun w => 2 - bareContacts G S w
  let c : ManyHigh.Context G H := ⟨hG, hNo14, hH.trans_le (by decide), hLowGrade,
    fun w hw => (hSpokes w hw).trans (by decide)⟩
  have hI10 : I.card = 10 := hu10
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have huI : u ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hu5 := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hu10
  have hOld (w : Fin 67) (hw : w ∈ I) : Bare G u w := (mem_filter.mp hw).2
  have hIL : I \ H = (lows H).filter (Bare G u) := by ext w; simp [I, lows, and_comm]
  have hWidth : spokes G H u + S.card = 10 := by
    have hCut := card_sdiff_add_card_inter I H
    rw [hIL] at hCut
    change spokes G H u + S.card = I.card at hCut
    omega
  have hW : W.card + S.card = 11 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, hH] at hCut
    change (H \ I).card + S.card = 12 at hCut
    change ((H \ I).erase u).card + S.card = 11
    rw [card_erase_of_mem huOut]
    omega
  have hSix (w : Fin 67) (hw : w ∈ S) : spokes G H w ≤ 6 := by
    have hwH := (mem_inter.mp hw).2
    have hCap := hSpokes w hwH
    by_contra! hMany
    have hw7 : spokes G H w = 7 := by omega
    have hEdge := hOld w (mem_inter.mp hw).1
    have hReverse : Bare G w u := ⟨hEdge.1.symm, fun ⟨z, hzw, hzu⟩ => hEdge.2 ⟨z, hzu, hzw⟩⟩
    exact ten_twelve_high_seven_spoke_no_grade_ten_mate hG hNo14 hAlpha hLowGrade hH
      hSpokes hwH hu hw7 hReverse hu10
  have hMSub : M ⊆ W := by
    intro w hw
    obtain ⟨hwH, hw7⟩ := mem_filter.mp hw
    have hwI : w ∉ I := by
      intro hwI
      have hCap := hSix w (mem_inter.mpr ⟨hwI, hwH⟩)
      omega
    exact mem_erase.mpr ⟨fun heq => (show spokes G H u ≠ 7 by omega) (heq ▸ hw7),
      mem_sdiff.mpr ⟨hwH, hwI⟩⟩
  have hvM : v ∈ M := mem_filter.mpr ⟨hv, hv7⟩
  have hvW : v ∈ W := hMSub hvM
  have hOne (w : Fin 67) (hw : w ∈ M) : bareContacts G S w ≤ 1 := by
    obtain ⟨hwH, hw7⟩ := mem_filter.mp hw
    have hGrade := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH
      hwH hw7
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) w
    rw [univ_inter] at hSplit
    change spokes G H w + bareContacts G H w = bareDegree G w at hSplit
    have hCap : bareContacts G S w ≤ bareContacts G H w :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hMarked := c.marked_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
    (∑ w ∈ S, (8 - spokes G H w)) + ∑ w ∈ W, D w ≤ 5 * I.card + 2 * H.card + S.card at hMarked
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hRetain : bareContacts G (I \ H) u = spokes G H u := by
    change ((I \ H).filter (Bare G u)).card = ((lows H).filter (Bare G u)).card
    rw [filter_eq_self.mpr (fun w hw => hOld w (mem_sdiff.mp hw).1), hIL]
  have hDeficit : (∑ w ∈ S, (8 - spokes G H w)) =
      2 * S.card + ∑ w ∈ S, (6 - spokes G H w) := by
    have hEach (w : Fin 67) (hw : w ∈ S) : 8 - spokes G H w = 2 + (6 - spokes G H w) := by
      have hCap := hSix w hw
      omega
    rw [sum_congr rfl hEach, sum_add_distrib]
    simp [Nat.mul_comm]
  have hShort := sum_le_sum (s := M) (fun w hw => show 1 ≤ D w by
    have hCap := hOne w hw
    change 1 ≤ 2 - bareContacts G S w
    omega)
  simp only [sum_const, smul_eq_mul, mul_one] at hShort
  have hShortLe := sum_le_sum_of_subset_of_nonneg (f := D) hMSub (fun _ _ _ => Nat.zero_le _)
  have hMPos : 0 < M.card := card_pos.mpr ⟨v, hvM⟩
  have hMEq : M.card = 1 := by omega
  have hDOne : (∑ w ∈ W, D w) = 1 := by omega
  have hSixEq (w : Fin 67) (hw : w ∈ S) : spokes G H w = 6 := by
    have hTerm := single_le_sum (s := S) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hw
    have hCap := hSix w hw
    omega
  have hUnique (w : Fin 67) (hw : w ∈ H) (hw7 : spokes G H w = 7) : w = v :=
    card_le_one.mp hMEq.le w (mem_filter.mpr ⟨hw, hw7⟩) v hvM
  have hOneV : bareContacts G S v = 1 := by
    have hUpper := hOne v hvM
    have hTerm := single_le_sum (s := W) (f := D) (fun _ _ => Nat.zero_le _) hvW
    change 2 - bareContacts G S v ≤ _ at hTerm
    omega
  have hOthers (w : Fin 67) (hw : w ∈ W) (hwv : w ≠ v) : 2 ≤ bareContacts G S w := by
    have hSub : insert w ({v} : Finset (Fin 67)) ⊆ W :=
      insert_subset hw (singleton_subset_iff.mpr hvW)
    have hTerm := sum_le_sum_of_subset_of_nonneg (f := D) hSub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (show w ∉ ({v} : Finset (Fin 67)) by simpa using hwv), sum_singleton] at hTerm
    change (2 - bareContacts G S w) + (2 - bareContacts G S v) ≤ _ at hTerm
    omega
  have hSelected (w : Fin 67) (hw : w ∈ S) : bareContacts G H w ≤ 3 := by
    have hC6 := hSixEq w hw
    have hGrade := (bare_degree_le_independence_number G w).trans hAlpha.le
    have hNotTen : bareDegree G w ≠ 10 := by
      intro hTen
      have hCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hTen
      omega
    have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) w
    rw [univ_inter] at hSplit
    change spokes G H w + bareContacts G H w = bareDegree G w at hSplit
    omega
  have hSupply := sum_le_sum (s := S) hSelected
  rw [sum_const, smul_eq_mul, sum_bareContacts_comm] at hSupply
  have hOutSub : insert u W ⊆ H := by
    apply insert_subset hu
    exact fun w hw => (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hUNotW : u ∉ W := notMem_erase _ _
  have hUsed := sum_le_sum_of_subset_of_nonneg (f := bareContacts G S)
    hOutSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hUNotW] at hUsed
  have hAtHub : bareContacts G S u = S.card := by
    change (S.filter (Bare G u)).card = S.card
    rw [filter_eq_self.mpr (fun w hw => hOld w (mem_inter.mp hw).1)]
  have hNeed := sum_le_sum (s := W) (fun w _ => show
    2 ≤ bareContacts G S w + D w by dsimp [D]; omega)
  simp only [sum_const, smul_eq_mul, sum_add_distrib] at hNeed
  refine ⟨hUnique, hSixEq, hOneV, hOthers, ?_⟩
  omega

#print axioms ten_twelve_high_grade_ten_profile_if_seven_spokes

end
end Erdos151.Order67.ElevenHighThirteen
