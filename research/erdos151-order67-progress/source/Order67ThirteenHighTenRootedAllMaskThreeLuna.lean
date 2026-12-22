import Order67ThirteenHighTenRootedJointPrefixLuna
import Order67ThirteenHighTenJointDegreeRefinement

/-! Immediate contradiction for the all-mask-three ten-spoke profile.
The three omitted high vertices (the root and the two common mask endpoints)
each contribute eight units to the genuine high-excess sum. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x q r : Fin 67}

theorem top_high_contact_all_mask_three_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hx : bareContacts G H x = 10)
    (hq : q ∈ H \ insert x (H.filter (Bare G x)))
    (hr : r ∈ H \ insert x (H.filter (Bare G x)))
    (hqr : q ≠ r)
    (hMasks : ∀ y ∈ H.filter (Bare G x), Bare G y q ∧ Bare G y r) : False := by
  classical
  let P : Finset (Fin 67) := H.filter (Bare G x)
  have hProfile := top_high_contact_root_row_profile ctx hH hAlpha hHigh hx
  change bareDegree G x = 10 ∧ x ∈ H ∧ P.card = 10 ∧ G.IsIndepSet P ∧
    OrdinaryLocal G P ∧ G.neighborFinset x = P ∧ PureAt G x ∧ G.degree x = 10 ∧
    63 ≤ ElevenHighThirteen.effective G P ∧ 13 + spokeDeficit G H P ≤ 26 ∧
    57 ≤ ∑ y ∈ P, ElevenHighThirteen.spokes G H y ∧
    ∀ y ∈ P, 6 ≤ bareDegree G y ∧ bareContacts G H y ≤ 3 ∧
      3 ≤ ElevenHighThirteen.spokes G H y ∧ ElevenHighThirteen.spokes G H y ≤ 7 ∧
      bareDegree G y ≤ 9 ∧ (bareDegree G y = 9 → PureAt G y) at hProfile
  rcases hProfile with ⟨hx10, hxH, hPcard, hPind, hLocal, hN, hPure,
    hDegree, hFloor, hBudget, hSpokes, hRows⟩
  have hxnotP : x ∉ P := by
    simp only [P, mem_filter]
    rintro ⟨_, hxx⟩
    exact G.irrefl hxx.1
  have hqH : q ∈ H := (mem_sdiff.mp hq).1
  have hrH : r ∈ H := (mem_sdiff.mp hr).1
  have hqnot : q ∉ insert x P := (mem_sdiff.mp hq).2
  have hrnot : r ∉ insert x P := (mem_sdiff.mp hr).2
  have hqnotP : q ∉ P := fun h => hqnot (mem_insert_of_mem h)
  have hrnotP : r ∉ P := fun h => hrnot (mem_insert_of_mem h)
  have hqne : q ≠ x := by intro h; subst q; exact hqnot (mem_insert_self _ _)
  have hrne : r ≠ x := by intro h; subst r; exact hrnot (mem_insert_self _ _)
  have hxOutside : x ∈ H \ P := mem_sdiff.mpr ⟨hxH, hxnotP⟩
  have hqOutside : q ∈ H \ P := mem_sdiff.mpr ⟨hqH, hqnotP⟩
  have hrOutside : r ∈ H \ P := mem_sdiff.mpr ⟨hrH, hrnotP⟩
  have hPsub : P ⊆ H := filter_subset _ _
  have hPin : P ∩ H = P := inter_eq_left.mpr hPsub
  have hSymm (a b : Fin 67) (hab : Bare G a b) : Bare G b a := by
    refine ⟨hab.1.symm, ?_⟩
    rintro ⟨w, hwb, hwa⟩
    exact hab.2 ⟨w, hwa, hwb⟩
  have hContacts : ∀ z ∈ ({x, q, r} : Finset (Fin 67)),
      bareContacts G (P ∩ H) z = 10 := by
    intro z hz
    have hFilter : P.filter (Bare G z) = P := by
      apply filter_eq_self.mpr
      intro y hyP
      have hyH : y ∈ H := hPsub hyP
      have hyx : Bare G y x := hSymm x y (mem_filter.mp (show y ∈ P from hyP)).2
      have hyz : Bare G y z := by
        have hzCases : z = x ∨ z = q ∨ z = r := by
          simpa only [mem_insert, mem_singleton] using hz
        rcases hzCases with hzx | hzq | hzr
        · rw [hzx]
          exact hyx
        · rw [hzq]
          exact (hMasks y hyP).1
        · rw [hzr]
          exact (hMasks y hyP).2
      exact hSymm y z hyz
    rw [hPin]
    change (P.filter (Bare G z)).card = 10
    rw [hFilter, hPcard]
  have hCoreSubset : ({x, q, r} : Finset (Fin 67)) ⊆ H \ P := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hxOutside
    · exact hqOutside
    · exact hrOutside
  have hCoreCard : ({x, q, r} : Finset (Fin 67)).card = 3 := by
    simp [hqne, hrne, hqr, Ne.symm hqne, Ne.symm hrne]
  have hExcess : 24 ≤ bareHighExcess G H P := by
    have hSub := sum_le_sum_of_subset_of_nonneg hCoreSubset
      (f := fun z => bareContacts G (P ∩ H) z - 2)
      (fun z hz _ => Nat.zero_le _)
    have hCoreSum : (∑ z ∈ ({x, q, r} : Finset (Fin 67)),
        (bareContacts G (P ∩ H) z - 2)) = 24 := by
      rw [show (∑ z ∈ ({x, q, r} : Finset (Fin 67)),
          (bareContacts G (P ∩ H) z - 2)) =
          ∑ z ∈ ({x, q, r} : Finset (Fin 67)), 8 by
            apply sum_congr rfl
            intro z hz
            rw [hContacts z hz]]
      simp [hCoreCard]
    change 24 ≤ ∑ z ∈ H \ P, (bareContacts G (P ∩ H) z - 2)
    rw [← hCoreSum]
    exact hSub
  let degreeScore : Fin 67 → ℕ := fun _ => 100
  let lowScore : Fin 67 → ℕ := fun _ => 16
  have hDegreeScore : ∀ y ∈ P,
      2 * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y := by
    intro y hy
    have hb := (hRows y hy).2.2.2.2.1
    have hdeg := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
      (fun ⟨S, hS, hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) y
    simp only [degreeScore, purity]
    omega
  have hLowScore : ∀ y ∈ P,
      2 * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤
        lowScore y + purity G y := by
    intro y hy
    have hRow := hRows y hy
    have hb9 : bareDegree G y ≤ 9 := hRow.2.2.2.2.1
    have hContactsY : bareContacts G H y = 3 := by
      have hUpper := hRow.2.1
      have hLower : 3 ≤ bareContacts G H y := by
        have hxy : Bare G y x := hSymm x y (mem_filter.mp hy).2
        have hFilter : ({x, q, r} : Finset (Fin 67)) ⊆ H.filter (Bare G y) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hxH, hxy⟩
          · exact mem_filter.mpr ⟨hqH, (hMasks y hy).1⟩
          · exact mem_filter.mpr ⟨hrH, (hMasks y hy).2⟩
        have hc := card_le_card hFilter
        simpa [bareContacts, hCoreCard] using hc
      omega
    have hCap := initial_high_caps ctx hH hAlpha (mem_filter.mp hy).1
    dsimp only at hCap
    rcases hCap with ⟨_, _, _, _, hLow⟩
    have hp := Nat.zero_le (purity G y)
    by_cases hb9' : bareDegree G y = 9
    · have hnot10 : bareDegree G y ≠ 10 := by omega
      have hLow' : ordinaryContacts G (lows H) y - purity G y ≤ 11 - 3 := by
        simpa [hnot10, hb9', hContactsY] using hLow
      have hOrd : ordinaryContacts G (lows H) y ≤ 8 + purity G y := by omega
      have hBonus : 2 * (bareDegree G y - 5) = 8 := by omega
      simp only [lowScore]
      rw [hBonus]
      omega
    · have hnot10 : bareDegree G y ≠ 10 := by omega
      have hb8 : bareDegree G y ≤ 8 := by omega
      have hLow' : ordinaryContacts G (lows H) y - purity G y ≤ 13 - 3 := by
        simpa [hnot10, hb9', hContactsY] using hLow
      have hOrd : ordinaryContacts G (lows H) y ≤ 10 + purity G y := by omega
      have hBonus : 2 * (bareDegree G y - 5) ≤ 6 := by omega
      simp only [lowScore]
      omega
  have hScore := top_high_contact_rooted_joint_score ctx hH hAlpha hHigh hx 2
    degreeScore lowScore (by
      intro y hy
      exact hDegreeScore y (by simpa [P] using hy)) (by
      intro y hy
      exact hLowScore y (by simpa [P] using hy))
  dsimp only at hScore
  have hFinal := hScore.2
  change 2 * (13 + bareHighExcess G H P) + 258 ≤ (∑ y ∈ P, lowScore y) + 170 at hFinal
  have hUpper : (∑ y ∈ P, lowScore y) + 170 ≤ 330 := by
    simp [lowScore, hPcard]
  have hLower : 332 ≤ 2 * (13 + bareHighExcess G H P) + 258 := by omega
  omega

#print axioms top_high_contact_all_mask_three_impossible

end Erdos151.Order67.RankTenJoint
