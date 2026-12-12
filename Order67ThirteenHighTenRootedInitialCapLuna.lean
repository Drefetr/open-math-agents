import Order67ThirteenHighTenRootedJointPrefixLuna
import Order67ThirteenHighTenJointDegreeRefinement

/-! The genuine rooted support imposes an exact initial-cap inequality on
the total number of spokes meeting the two omitted high vertices. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x q r : Fin 67}

theorem top_high_contact_initial_mask_score
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 6 ≤ bareDegree G y)
    (hx : bareContacts G H x = 10)
    (hq : q ∈ H \ insert x (H.filter (Bare G x)))
    (hr : r ∈ H \ insert x (H.filter (Bare G x)))
    (hqr : q ≠ r) :
    let P := H.filter (Bare G x)
    2 * bareHighExcess G H P +
      (∑ y ∈ P, bareContacts G {q, r} y) ≤ 66 := by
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
  have hCoreCard : ({x, q, r} : Finset (Fin 67)).card = 3 := by
    simp [hqr, Ne.symm hqne, Ne.symm hrne]
  have hCorePDisj : Disjoint ({x, q, r} : Finset (Fin 67)) P := by
    rw [Finset.disjoint_left]
    intro y hyCore hyP
    simp only [mem_insert, mem_singleton] at hyCore
    rcases hyCore with hyx | hyq | hyr
    · subst y
      exact hxnotP hyP
    · subst y
      exact hqnotP hyP
    · subst y
      exact hrnotP hyP
  have hCoreUnionSub : ({x, q, r} : Finset (Fin 67)) ∪ P ⊆ H := by
    intro y hy
    rcases mem_union.mp hy with hyCore | hyP
    · simp only [mem_insert, mem_singleton] at hyCore
      rcases hyCore with rfl | rfl | rfl
      · exact hxH
      · exact hqH
      · exact hrH
    · exact filter_subset _ _ hyP
  have hCoreUnionCard : (({x, q, r} : Finset (Fin 67)) ∪ P).card = 13 := by
    rw [card_union_of_disjoint hCorePDisj, hCoreCard, hPcard]
  have hCoreUnion : ({x, q, r} : Finset (Fin 67)) ∪ P = H :=
    eq_of_subset_of_card_le hCoreUnionSub (by rw [hCoreUnionCard, hH])
  have hSymm (a b : Fin 67) (hab : Bare G a b) : Bare G b a := by
    refine ⟨hab.1.symm, ?_⟩
    rintro ⟨w, hwb, hwa⟩
    exact hab.2 ⟨w, hwa, hwb⟩
  let k : Fin 67 → ℕ := fun y => bareContacts G ({q, r} : Finset (Fin 67)) y
  have hk (y : Fin 67) : k y ≤ 2 := by
    change (({q, r} : Finset (Fin 67)).filter (Bare G y)).card ≤ 2
    exact (card_le_card (filter_subset _ _)).trans (by simp [hqr])
  have hContactProfile : ∀ y ∈ P, bareContacts G H y = 1 + k y := by
    intro y hy
    have hyx : Bare G y x := hSymm x y (mem_filter.mp hy).2
    have hPFilter : P.filter (Bare G y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro z hzP hyz
      by_cases hyzEq : y = z
      · subst z
        exact hyz.1.ne rfl
      · have hyPSet : y ∈ (↑P : Set (Fin 67)) := by simpa using hy
        have hzPSet : z ∈ (↑P : Set (Fin 67)) := by simpa using hzP
        exact hPind hyPSet hzPSet hyzEq hyz.1
    have hCoreFilter : ({x, q, r} : Finset (Fin 67)).filter (Bare G y) =
        insert x (({q, r} : Finset (Fin 67)).filter (Bare G y)) := by
      ext z
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hmem, hzy⟩
        rcases hmem with hzx | hzqr
        · exact Or.inl hzx
        · rcases hzqr with hzq | hzr
          · exact Or.inr ⟨Or.inl hzq, hzy⟩
          · exact Or.inr ⟨Or.inr hzr, hzy⟩
      · rintro (hzx | ⟨hzmem, hzy⟩)
        · exact ⟨Or.inl hzx, by simpa [hzx] using hyx⟩
        · rcases hzmem with hzq | hzr
          · exact ⟨Or.inr (Or.inl hzq), hzy⟩
          · exact ⟨Or.inr (Or.inr hzr), hzy⟩
    have hFiltUnion : H.filter (Bare G y) =
        (({x, q, r} : Finset (Fin 67)).filter (Bare G y)) := by
      rw [← hCoreUnion, filter_union, hPFilter, union_empty]
    change (H.filter (Bare G y)).card = 1 + k y
    rw [hFiltUnion, hCoreFilter]
    change (insert x (({q, r} : Finset (Fin 67)).filter (Bare G y))).card = 1 + k y
    have hxK : x ∉ ({q, r} : Finset (Fin 67)).filter (Bare G y) := by
      intro hxK
      rcases mem_filter.mp hxK with ⟨hqOrR, _⟩
      simp only [mem_insert, mem_singleton] at hqOrR
      rcases hqOrR with hqEq | hrEq
      · exact hqne hqEq.symm
      · exact hrne hrEq.symm
    rw [card_insert_of_notMem hxK]
    change #(({q, r} : Finset (Fin 67)).filter (Bare G y)) + 1 =
      1 + bareContacts G ({q, r} : Finset (Fin 67)) y
    simp only [bareContacts]
    omega
  let degreeScore : Fin 67 → ℕ := fun _ => 100
  let lowScore : Fin 67 → ℕ := fun y => 18 - k y
  have hDegreeScore : ∀ y ∈ P,
      2 * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y := by
    intro y hy
    have hb := (hRows y hy).2.2.2.2.1
    have hdeg := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
      (fun ⟨S, hS, hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) y
    simp only [degreeScore]
    omega
  have hLowScore : ∀ y ∈ P,
      2 * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤
        lowScore y + purity G y := by
    intro y hy
    have hRow := hRows y hy
    have hb9 : bareDegree G y ≤ 9 := hRow.2.2.2.2.1
    have hContactsY : bareContacts G H y = 1 + k y := hContactProfile y hy
    have hCap := initial_high_caps ctx hH hAlpha (mem_filter.mp hy).1
    dsimp only at hCap
    rcases hCap with ⟨_, _, _, _, hLow⟩
    by_cases hb9' : bareDegree G y = 9
    · have hnot10 : bareDegree G y ≠ 10 := by omega
      have hLow' : ordinaryContacts G (lows H) y ≤ 11 - (1 + k y) + purity G y := by
        simpa [hnot10, hb9', hContactsY] using hLow
      have hBonus : 2 * (bareDegree G y - 5) = 8 := by omega
      simp only [lowScore]
      omega
    · have hnot10 : bareDegree G y ≠ 10 := by omega
      have hb8 : bareDegree G y ≤ 8 := by omega
      have hLow' : ordinaryContacts G (lows H) y ≤ 13 - (1 + k y) + purity G y := by
        simpa [hnot10, hb9', hContactsY] using hLow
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
  change 2 * (13 + bareHighExcess G H P) + 258 ≤
    (∑ y ∈ P, (18 - k y)) + 170 at hFinal
  have hCancel : (∑ y ∈ P, (18 - k y)) + (∑ y ∈ P, k y) = 180 := by
    calc
      _ = ∑ y ∈ P, ((18 - k y) + k y) := by rw [← sum_add_distrib]
      _ = ∑ y ∈ P, 18 := by
        apply sum_congr rfl
        intro y hy
        have := hk y
        omega
      _ = 180 := by simp [hPcard]
  change 2 * bareHighExcess G H P + (∑ y ∈ P, k y) ≤ 66
  omega

#print axioms top_high_contact_initial_mask_score

end Erdos151.Order67.RankTenJoint
