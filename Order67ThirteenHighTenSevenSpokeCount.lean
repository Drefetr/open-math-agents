import Order67ThirteenHighTenSixSpokeDeficit
import Order67ThirteenHighTenSevenGradeNineSpoke

/-!
# Thirteen highs at independence ten: bounding the number of seven-spoke highs

Using the retained-cap inequality `spokeDeficit(K) + markedShortage(K) <= 13` for a
`(6,9)` successor `K`, together with

* each omitted seven-spoke high contributes at least one to `markedShortage`
  (its bare high contact count is at most one), and
* if no seven-spoke high is selected then `δ7 >= 5` (all five selected highs have
  `c <= 6`),

we obtain `m <= 3` in the branch where `K ∩ H` contains no seven-spoke high.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- An omitted seven-spoke high contributes at least one to the marked shortage. -/
theorem thirteen_ten_omitted_seven_spoke_shortage
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {K : Finset (Fin 67)} {z : Fin 67} (hzH : z ∈ H) (hz7 : spokes G H z = 7) :
    1 ≤ 2 - bareContacts G (K ∩ H) z := by
  have hcont : bareContacts G (K ∩ H) z ≤ bareContacts G H z := by
    have hsub : (K ∩ H).filter (Bare G z) ⊆ H.filter (Bare G z) := by
      intro w hw
      exact mem_filter.mpr ⟨inter_subset_right (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    exact card_le_card hsub
  have hle1 : bareContacts G H z ≤ 1 :=
    thirteen_ten_seven_spoke_contacts_le_one hG hNo14 hAlpha hLow hB hzH hz7
  omega

#print axioms thirteen_ten_omitted_seven_spoke_shortage

open Classical in
/-- If no selected high has seven spokes, the total `7`-spoke deficit is at least
five. -/
theorem thirteen_ten_no_seven_spoke_delta7_ge_five
    (hH : H.card = 13) {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hWidth : (K ∩ H).card = 5)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7) :
    5 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x) := by
  have hEach (x : Fin 67) (hx : x ∈ K ∩ H) : 1 ≤ 7 - spokes G H x := by
    have hle := hSpokes x (mem_inter.mp hx).2
    have hne := hNoSel x hx
    omega
  have h := sum_le_sum (s := K ∩ H) (fun x hx => hEach x hx)
  simpa [hWidth] using h

#print axioms thirteen_ten_no_seven_spoke_delta7_ge_five

open Classical in
/-- In the no-selected-seven-spoke branch, the number of seven-spoke highs is at
most three. -/
theorem thirteen_ten_seven_spoke_count_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hNoSel : ∀ x ∈ K ∩ H, spokes G H x ≠ 7) :
    (H.filter (fun x => spokes G H x = 7)).card ≤ 3 := by
  have hSpokes : ∀ x ∈ H, spokes G H x ≤ 7 :=
    fun x hx => ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hx
  -- the retained-cap inequality
  have hCap := thirteen_ten_six_spoke_deficit_cap hG hNo14 hAlpha hLow hH hK hK10 hv hWidth hKeep
  -- rewrite `spokeDeficit` in terms of `δ7`
  have hSpokeEq : spokeDeficit G H K = (∑ x ∈ K ∩ H, (7 - spokes G H x)) + 5 := by
    change (∑ x ∈ K ∩ H, (8 - spokes G H x)) =
      (∑ x ∈ K ∩ H, (7 - spokes G H x)) + 5
    have hEach (x : Fin 67) (hx : x ∈ K ∩ H) : 8 - spokes G H x = (7 - spokes G H x) + 1 := by
      have := hSpokes x (mem_inter.mp hx).2
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, Finset.sum_const, smul_eq_mul, hWidth]
  -- the shortage is at least the number of seven-spoke highs
  let S7 := H.filter (fun x => spokes G H x = 7)
  have hS7sub : S7 ⊆ (H \ K).erase v := by
    intro z hz
    obtain ⟨hzH, hz7⟩ := mem_filter.mp hz
    have hzK : z ∉ K := by
      intro hzK'
      exact hNoSel z (mem_inter.mpr ⟨hzK', hzH⟩) hz7
    have hzv : z ≠ v := by
      intro h
      rw [h] at hz7
      omega
    exact mem_erase.mpr ⟨hzv, mem_sdiff.mpr ⟨hzH, hzK⟩⟩
  have hShortage : S7.card ≤ markedShortage G H K v := by
    have hf1 : ∀ z ∈ S7, 1 ≤ 2 - bareContacts G (K ∩ H) z :=
      fun z hz => thirteen_ten_omitted_seven_spoke_shortage hG hNo14 hAlpha hLow hB
        (mem_filter.mp hz).1 (mem_filter.mp hz).2
    have h1 : S7.card ≤ ∑ z ∈ S7, (2 - bareContacts G (K ∩ H) z) := by
      have := sum_le_sum (s := S7) (fun z hz => hf1 z hz)
      simpa using this
    have h2 : (∑ z ∈ S7, (2 - bareContacts G (K ∩ H) z)) ≤
        ∑ z ∈ (H \ K).erase v, (2 - bareContacts G (K ∩ H) z) :=
      sum_le_sum_of_subset_of_nonneg hS7sub (fun _ _ _ => Nat.zero_le _)
    change S7.card ≤ ∑ z ∈ (H \ K).erase v, (2 - bareContacts G (K ∩ H) z)
    omega
  -- combine
  have hDelta := thirteen_ten_no_seven_spoke_delta7_ge_five hH hK hK10 hWidth hNoSel hSpokes
  rw [hSpokeEq] at hCap
  change S7.card ≤ 3
  omega

#print axioms thirteen_ten_seven_spoke_count_le_three

end

end Erdos151.Order67.ElevenHighThirteen
