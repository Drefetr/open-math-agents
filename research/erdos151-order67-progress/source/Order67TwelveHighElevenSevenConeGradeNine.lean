import Order67TwelveHighElevenSevenConePure
import Order67TwelveHighUpperIsolation

/-! A grade-nine mate has no high nonbare neighbors and four pure bare high neighbors. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts fiber_contact)
open ElevenHighThirteen (spokes effective bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut markedShortage)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def nonbareOrdinary (G : SimpleGraph (Fin 67)) (p : Fin 67) : Finset (Fin 67) :=
  (G.neighborFinset p).filter (fun x => ¬ Bare G p x)

open Classical in
theorem nonbare_ord_card (p : Fin 67) : (nonbareOrdinary G p).card + bareDegree G p = G.degree p := by
  have hEq : (G.neighborFinset p).filter (Bare G p) = bareRow G p := by
    ext x
    simp only [mem_filter, mem_neighborFinset, bareRow, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have hPart := card_filter_add_card_filter_not (s := G.neighborFinset p) (Bare G p)
  rw [hEq, G.card_neighborFinset_eq_degree] at hPart
  change bareDegree G p + (nonbareOrdinary G p).card = G.degree p at hPart
  omega

open Classical in
theorem nonbare_ord_no_triangle (hG : G.CliqueFree 4) (p : Fin 67) :
    G.CliqueFreeOn (nonbareOrdinary G p : Set (Fin 67)) 3 := by
  intro T hT hCl
  exact hG _ (hCl.insert (a := p) fun x hx => (G.mem_neighborFinset p x).1 (mem_filter.mp (hT hx)).1)

open Classical in
theorem bare_row_union_nonbare_independent {p : Fin 67} {T : Finset (Fin 67)}
    (hT : G.IsIndepSet T) (hSub : T ⊆ nonbareOrdinary G p) :
    G.IsIndepSet (bareRow G p ∪ T : Finset (Fin 67)) ∧ Disjoint (bareRow G p) T := by
  let B := bareRow G p
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ p
  have hMiss (a : Fin 67) (ha : a ∈ B) (b : Fin 67) (hb : b ∈ T) : ¬ G.Adj a b := by
    intro hEdge
    exact (mem_filter.mp ha).2.2 ⟨b, ((G.mem_neighborFinset p b).1 (mem_filter.mp (hSub hb)).1).symm, hEdge.symm⟩
  refine ⟨?_, disjoint_left.mpr (fun x hx hxt => (mem_filter.mp (hSub hxt)).2 ((mem_filter.mp hx).2))⟩
  intro a ha b hb hne hEdge
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact hB ha hb hne hEdge
  · exact hMiss a ha b hb hEdge
  · exact hMiss b hb a ha hEdge.symm
  · exact hT ha hb hne hEdge

open Classical in
private theorem pair_from_triangle_free {M : Finset (Fin 67)}
    (hFree : G.CliqueFreeOn (M : Set (Fin 67)) 3) (hM3 : 3 ≤ M.card) :
    ∃ T ⊆ M, G.IsIndepSet T ∧ T.card = 2 := by
  by_contra hNo
  obtain ⟨R, hRM, hR3⟩ := exists_subset_card_eq hM3
  apply hFree (coe_subset.mpr hRM)
  refine ⟨?_, hR3⟩
  intro x hx y hy hne
  by_contra he
  let T : Finset (Fin 67) := {x,y}
  have hTM : T ⊆ M := insert_subset (hRM hx) (singleton_subset_iff.mpr (hRM hy))
  have hT2 : T.card = 2 := by simp [T, hne]
  have hT : G.IsIndepSet T := indep_insert_of_misses (by simp) (fun w hw => (mem_singleton.mp hw).symm ▸ he)
  exact hNo ⟨T, hTM, hT, hT2⟩

open Classical in
theorem SevenContext.grade_nine_mate_profile (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hCone : ConeGeometry G H v p)
    (hp9 : bareDegree G p = 9) :
    G.degree p = 13 ∧ spokes G H p = 0 ∧
    pureHighs G H = sevenHighs G H ∩ bareRow G p ∧ (pureHighs G H).card = 4 ∧
    (∀ x ∈ nonbareOrdinary G p, x ∉ H) ∧
    (∀ w ∈ bareRow G p ∩ H, w ∉ pureHighs G H → spokes G H w = 6) ∧
    ∀ w ∈ H \ insert p (bareRow G p), 2 ≤ bareContacts G (bareRow G p ∩ H) w := by
  let B := bareRow G p
  let S := B ∩ H
  let M := nonbareOrdinary G p
  let P := pureHighs G H
  let R := S.filter (fun w => spokes G H w = 7)
  obtain ⟨_, _, hPCap, hPCap12, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hD12 := c.grade_eight_seven_mate_degree_at_least_twelve hv hv8 hv7 hCone
  have hD13 := (c.toContext.seven_upper c.spokesCap).degree_le_thirteen p
  have hp := hCone.mate_mem
  have hB9 : B.card = 9 := hp9
  have hpB : p ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hpM : p ∉ M := fun h => G.irrefl ((G.mem_neighborFinset p p).1 (mem_filter.mp h).1)
  have hMCount := nonbare_ord_card (G := G) p
  change M.card + bareDegree G p = G.degree p at hMCount
  have hFree := nonbare_ord_no_triangle c.fourFree p
  have hSCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hSCut
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hKeep
  have hKeepFull : bareContacts G B p = 9 := by
    change (B.filter (Bare G p)).card = 9
    rw [filter_eq_self.mpr (fun _ (hw : _ ∈ B) => (mem_filter.mp hw).2), hB9]
  have hRP (w : Fin 67) (hw : w ∈ R) : w ∈ P := by
    obtain ⟨hwS, hw7⟩ := mem_filter.mp hw
    obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
    have he := (mem_filter.mp hwB).2
    have hwp : Bare G w p := ⟨he.1.symm, fun ⟨z, hzw, hzp⟩ => he.2 ⟨z, hzp, hzw⟩⟩
    have hHi : 0 < bareContacts G H w := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hwp⟩⟩
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hCap := c.sevenGrade w hwH hw7
    exact mem_filter.mpr ⟨hwH, c.grade_eight_seven_pure hwH (by omega) hw7⟩
  have hPair {T : Finset (Fin 67)} (hTM : T ⊆ M) (hT : G.IsIndepSet T) (hT2 : T.card = 2) :
      let K := B ∪ T
      sevenSpokeLoss G H K + spokes G H p + markedShortage G H K p ≤ 5 ∧
      81 ≤ (∑ w ∈ K, bareDegree G w) := by
    dsimp only
    let K := B ∪ T
    obtain ⟨hK, hDis⟩ := bare_row_union_nonbare_independent hT hTM
    have hK11 : K.card = 11 := by
      change (B ∪ T).card = 11
      rw [card_union_of_disjoint hDis, hB9, hT2]
    have hLocal := ordinary_local_of_maximum_independent hK (hK11.trans c.eleven.symm)
    have hFloor : 74 ≤ effective G K := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal hK11
    have hpK : p ∉ K := fun h => (mem_union.mp h).elim hpB (fun h => hpM (hTM h))
    have hCenter := centered_excess hK hpK
    have hMarked := c.toContext.seven_marked_budget_with_shortage c.spokesCap hK (mem_sdiff.mpr ⟨hp, hpK⟩)
    have hLow : bareContacts G (B \ H) p ≤ bareContacts G (K \ H) p :=
      card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ subset_union_left))
    have hTotal : bareContacts G B p ≤ bareContacts G K p :=
      card_le_card (filter_subset_filter _ subset_union_left)
    change sevenSpokeLoss G H (bareRow G p ∪ T) + spokes G H p +
      markedShortage G H (bareRow G p ∪ T) p ≤ 5 ∧
      81 ≤ ∑ w ∈ bareRow G p ∪ T, bareDegree G w
    change bareContacts G (B \ H) p ≤ bareContacts G ((bareRow G p ∪ T) \ H) p at hLow
    change spokes G H p ≤ bareContacts G ((bareRow G p) \ H) p at hKeep
    change bareContacts G B p ≤ bareContacts G (bareRow G p ∪ T) p at hTotal
    change 74 ≤ effective G (bareRow G p ∪ T) at hFloor
    change #(bareRow G p ∪ T) = 11 at hK11
    have hkj : bareContacts G (bareRow G p \ H) p = bareContacts G (B \ H) p := rfl
    exact ⟨by omega, by omega⟩
  obtain ⟨T, hTM, hT, hT2⟩ := pair_from_triangle_free hFree (show 3 ≤ M.card by omega)
  obtain ⟨hFit, _⟩ := hPair hTM hT hT2
  have hSub : S \ R ⊆ ((B ∪ T) ∩ H) \ sevenHighs G H := by
    intro w hw
    obtain ⟨hwS, hwR⟩ := mem_sdiff.mp hw
    obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_left _ hwB, hwH⟩, fun he =>
      hwR (mem_filter.mpr ⟨hwS, (mem_filter.mp he).2⟩)⟩
  have hCount := (card_le_card hSub).trans (c.nonseven_high_count_le_loss (B ∪ T))
  have hPart := card_sdiff_add_card_eq_card (show R ⊆ S from filter_subset _ _)
  have hR4 : 4 ≤ R.card := by omega
  have hRle := card_le_card hRP
  change P.card ≤ 4 at hPCap
  have hP4 : P.card = 4 := by omega
  have hDEq : G.degree p = 13 := by
    by_contra he
    have hSmall := hPCap12 (by omega)
    change P.card ≤ 2 at hSmall
    omega
  have hM4 : M.card = 4 := by omega
  have hPEq : R = P := eq_of_subset_of_card_le hRP (by omega)
  have hNormal {T : Finset (Fin 67)} (hTM : T ⊆ M) (hT : G.IsIndepSet T) (hT2 : T.card = 2) :
      let K := B ∪ T
      sevenSpokeLoss G H K + spokes G H p = 5 ∧ markedShortage G H K p = 0 ∧
      ∀ w ∈ T ∩ H, spokes G H w = 7 := by
    dsimp only
    let K := B ∪ T
    obtain ⟨hBudget, _⟩ := hPair hTM hT hT2
    have hSub : S \ R ⊆ (K ∩ H) \ sevenHighs G H := by
      intro w hw
      obtain ⟨hwS, hwR⟩ := mem_sdiff.mp hw
      obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_left _ hwB, hwH⟩, fun he =>
        hwR (mem_filter.mpr ⟨hwS, (mem_filter.mp he).2⟩)⟩
    have hCount := (card_le_card hSub).trans (c.nonseven_high_count_le_loss K)
    have hS := c.nonseven_high_count_le_loss K
    have hD : (S \ R).card + spokes G H p = 5 := by omega
    change sevenSpokeLoss G H (bareRow G p ∪ T) + spokes G H p +
      markedShortage G H (bareRow G p ∪ T) p ≤ 5 at hBudget
    change #(S \ R) ≤ sevenSpokeLoss G H (bareRow G p ∪ T) at hCount
    have hEq1 : sevenSpokeLoss G H (B ∪ T) + spokes G H p = 5 := by
      change sevenSpokeLoss G H (bareRow G p ∪ T) + spokes G H p = 5
      omega
    have hEq2 : markedShortage G H (B ∪ T) p = 0 := by
      change markedShortage G H (bareRow G p ∪ T) p = 0
      omega
    refine ⟨hEq1, hEq2, ?_⟩
    intro w hw
    have hwM := hTM (mem_inter.mp hw).1
    have hwB : w ∉ B := fun h => (mem_filter.mp hwM).2 ((mem_filter.mp h).2)
    have hwD : w ∉ S \ R := fun h => hwB (mem_inter.mp (mem_sdiff.mp h).1).1
    by_contra he
    have hAll : insert w (S \ R) ⊆ (K ∩ H) \ sevenHighs G H := insert_subset
      (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩,
        fun hx => he (mem_filter.mp hx).2⟩) hSub
    have hBig := card_le_card hAll
    rw [card_insert_of_notMem hwD] at hBig
    change #(((B ∪ T) ∩ H) \ sevenHighs G H) ≤ sevenSpokeLoss G H (B ∪ T) at hS
    change #(S \ R) + 1 ≤ #(((B ∪ T) ∩ H) \ sevenHighs G H) at hBig
    omega
  have hMIndCap (U : Finset (Fin 67)) (hUM : U ⊆ M) (hInd : G.IsIndepSet U) : U.card ≤ 2 := by
    obtain ⟨hIU, hDis⟩ := bare_row_union_nonbare_independent hInd hUM
    have hMax := hIU.card_le_indepNum.trans_eq c.eleven
    rw [card_union_of_disjoint hDis, hB9] at hMax
    omega
  have hMLow (w : Fin 67) (hw : w ∈ M) : w ∉ H := by
    intro hwH
    have hPartner : ∃ z ∈ M.erase w, ¬ G.Adj w z := by
      by_contra! hAll
      have hI : G.IsIndepSet (M.erase w : Finset (Fin 67)) := by
        intro x hx y hy hn he
        have hTri : G.IsNClique 3 ({w,x,y} : Finset (Fin 67)) := by
          have hXY : G.IsClique (↑({x,y} : Finset (Fin 67)) : Set (Fin 67)) := by
            simpa using isClique_pair.mpr (fun _ => he)
          have hInsert : G.IsClique (insert w (↑({x,y} : Finset (Fin 67)) : Set (Fin 67))) := by
            rw [isClique_insert]
            refine ⟨hXY, ?_⟩
            intro b hb hwb
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
            rcases hb with hbx | hby
            · rw [hbx]; exact hAll x hx
            · rw [hby]; exact hAll y hy
          have hInsert' : G.IsClique (↑({w,x,y} : Finset (Fin 67)) : Set (Fin 67)) := by
            simpa using hInsert
          exact ⟨hInsert', by simp [(ne_of_mem_erase hx).symm, (ne_of_mem_erase hy).symm, hn]⟩
        exact hFree (coe_subset.mpr (insert_subset hw (insert_subset (mem_of_mem_erase hx)
          (singleton_subset_iff.mpr (mem_of_mem_erase hy))))) hTri
      have hToo := hMIndCap (M.erase w) (erase_subset _ _) hI
      rw [card_erase_of_mem hw, hM4] at hToo
      omega
    obtain ⟨z, hz, hMiss⟩ := hPartner
    let T : Finset (Fin 67) := {w,z}
    have hTM : T ⊆ M := insert_subset hw (singleton_subset_iff.mpr (mem_of_mem_erase hz))
    have hT2 : T.card = 2 := by simp [T, (ne_of_mem_erase hz).symm]
    have hTI : G.IsIndepSet T := indep_insert_of_misses (by simp)
      (fun x hx => (mem_singleton.mp hx).symm ▸ hMiss)
    obtain ⟨_, _, hAll7⟩ := hNormal hTM hTI hT2
    have hw7 := hAll7 w (mem_inter.mpr ⟨mem_insert_self _ _, hwH⟩)
    have hwB : w ∉ B := fun h => (mem_filter.mp hw).2 ((mem_filter.mp h).2)
    have hw8 : bareDegree G w ≠ 8 := fun h8 => by
      have hwP : w ∈ P := mem_filter.mpr ⟨hwH, c.grade_eight_seven_pure hwH h8 hw7⟩
      rw [← hPEq] at hwP
      exact hwB (mem_inter.mp (mem_filter.mp hwP).1).1
    have hwBnd := c.sevenGrade w hwH hw7
    have hwZero : bareContacts G H w = 0 := by
      have hSplit := bare_grade_spoke_split (G := G) (H := H) w
      omega
    have hFreeRest : G.CliqueFreeOn (M.erase w : Set (Fin 67)) 3 := fun U hU hCl =>
      hFree (hU.trans (coe_subset.mpr (erase_subset _ _))) hCl
    have h3 : 3 ≤ (M.erase w).card := by rw [card_erase_of_mem hw, hM4]
    obtain ⟨U, hUsub, hU, hU2⟩ := pair_from_triangle_free hFreeRest h3
    obtain ⟨_, hZero, _⟩ := hNormal (hUsub.trans (erase_subset _ _)) hU hU2
    have hwOut : w ∉ B ∪ U := fun h => (mem_union.mp h).elim hwB (fun h => (ne_of_mem_erase (hUsub h)) rfl)
    have hNe : w ≠ p := fun h => hpM (h ▸ hw)
    have hShort := single_le_sum (s := (H \ (B ∪ U)).erase p)
      (f := fun x => 2 - bareContacts G ((B ∪ U) ∩ H) x) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hNe, mem_sdiff.mpr ⟨hwH, hwOut⟩⟩)
    change 2 - bareContacts G ((B ∪ U) ∩ H) w ≤ markedShortage G H (B ∪ U) p at hShort
    have hMono : bareContacts G ((B ∪ U) ∩ H) w ≤ bareContacts G H w :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hHigh : (B ∪ T) ∩ H = S := by
    ext w
    simp only [S, mem_inter, mem_union]
    exact ⟨fun h => ⟨h.1.resolve_right (fun hw => hMLow w (hTM hw) h.2), h.2⟩,
      fun h => ⟨Or.inl h.1, h.2⟩⟩
  have hRaw := c.raw_with_pure_count (B ∪ T)
  rw [hHigh] at hRaw
  have hPIn : ((B ∪ T) ∩ pureHighs G H).card ≤ 4 := (card_le_card inter_subset_right).trans hPCap
  obtain ⟨hBudget, hRawFloor⟩ := hPair hTM hT hT2
  have hSize : (B ∪ T).card = 11 := by
    rw [card_union_of_disjoint (bare_row_union_nonbare_independent hT hTM).2, hB9, hT2]
  have hp0 : spokes G H p = 0 := by omega
  have hPEq' : P = sevenHighs G H ∩ B := by
    rw [← hPEq]
    ext w
    simp [R, S, sevenHighs, and_assoc, and_comm, and_left_comm]
  refine ⟨hDEq, hp0, hPEq', hP4, hMLow, ?_, ?_⟩
  · intro w hw hwP
    have hwD : w ∈ S \ R := mem_sdiff.mpr ⟨hw, fun he => by
      have hwR : w ∈ R := he
      rw [hPEq] at hwR
      exact hwP hwR⟩
    have hS5 : (S \ R).card = 5 := by omega
    by_contra he
    have hAt (x : Fin 67) (hx : x ∈ S \ R) :
        1 + (if x = w then 1 else 0) ≤ 7 - spokes G H x := by
      obtain ⟨hxS, hxR⟩ := mem_sdiff.mp hx
      have hCap := c.spokesCap x (mem_inter.mp hxS).2
      have hNe : spokes G H x ≠ 7 := fun he => hxR (mem_filter.mpr ⟨hxS, he⟩)
      by_cases he : x = w
      · subst x
        simp
        omega
      · simp only [if_neg he, add_zero]
        omega
    have hSum := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, hS5, sum_ite_eq'] at hSum
    rw [if_pos hwD] at hSum
    have hSub' := sum_le_sum_of_subset_of_nonneg (f := fun w => 7 - spokes G H w)
      (hSub.trans sdiff_subset) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ sevenSpokeLoss G H (B ∪ T) at hSub'
    omega
  · intro w hw
    obtain ⟨hwH, hwOut⟩ := mem_sdiff.mp hw
    have hwP : w ≠ p := fun h => hwOut (mem_insert.mpr (Or.inl h))
    have hwKT : w ∉ B ∪ T := fun h => (mem_union.mp h).elim (fun h => hwOut (mem_insert_of_mem h))
      (fun h => hMLow w (hTM h) hwH)
    obtain ⟨_, hShort0, _⟩ := hNormal hTM hT hT2
    have hS := single_le_sum (s := (H \ (B ∪ T)).erase p)
      (f := fun x => 2 - bareContacts G ((B ∪ T) ∩ H) x) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hwP, mem_sdiff.mpr ⟨hwH, hwKT⟩⟩)
    change _ ≤ markedShortage G H (B ∪ T) p at hS
    rw [hHigh] at hS
    change markedShortage G H (B ∪ T) p = 0 at hShort0
    change 2 - bareContacts G (bareRow G p ∩ H) w ≤ markedShortage G H (B ∪ T) p at hS
    omega

open Classical in
theorem SevenContext.grade_nine_mate_impossible (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hCone : ConeGeometry G H v p)
    (hp9 : bareDegree G p = 9) : False := by
  obtain ⟨hp13, hp0, hP, hP4, _, hDef, hCross⟩ := c.grade_nine_mate_profile hv hv8 hv7 hCone hp9
  let P := pureHighs G H
  let S := bareRow G p ∩ H
  let W := H \ insert p S
  let D := S \ P
  let A := bareRow G v
  let O := univ \ A
  let F (a : Fin 67) := fiber G A O a
  let Y := O ∩ (H \ P)
  let N (a : Fin 67) := fiber G A Y a
  have hp := hCone.mate_mem
  have hpA : p ∈ A := by
    change p ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_self _ _
  have hS9 : S.card = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change S.card + spokes G H p = bareDegree G p at hCut
    omega
  have hPSub : P ⊆ S := by
    intro x hx
    have hx' : x ∈ sevenHighs G H ∩ bareRow G p := hP ▸ hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx').2, (mem_filter.mp (mem_inter.mp hx').1).1⟩
  have hD5 : D.card = 5 := by rw [show D = S \ P from rfl, card_sdiff_of_subset hPSub, hS9, hP4]
  have hpP : p ∉ P := fun h => G.irrefl (mem_filter.mp (mem_inter.mp (hPSub h)).1).2.1
  have hPH : P ⊆ H := filter_subset _ _
  have hY7 : Y.card ≤ 7 := by
    have hSub : Y ⊆ (H \ P).erase p := fun x hx =>
      mem_erase.mpr ⟨fun he => (mem_sdiff.mp (mem_inter.mp hx).1).2 (he.symm ▸ hpA), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hp, hpP⟩), card_sdiff_of_subset hPH, c.twelve, hP4] at h
    exact h
  have hWeight (a : Fin 67) (ha : a ∈ A) : 5 * (F a).card ≤ 10 + 3 * (N a).card :=
    (TwelveHighUpper.private_fiber_pure_and_nonpure_bounds c.fourFree hPH
      (fun x hx => (mem_filter.mp hx).2) hCone.mixed_adjacent hCone.no_triple ha).1
  have hLarge : ∃ a ∈ A, (F a).card = 5 := by
    by_contra hNone
    have hEach (a : Fin 67) (ha : a ∈ A) : 2 * (F a).card ≤ 4 + (N a).card := by
      have hCap := hCone.fiber_card_le_five c.fourFree ha
      change (F a).card ≤ 5 at hCap
      have hStrict : (F a).card ≠ 5 := fun he => hNone ⟨a, ha, he⟩
      have := hWeight a ha
      omega
    have hSum := sum_le_sum hEach
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hSum
    have hFsum : (∑ a ∈ A, (F a).card) = (oneContact G A O).card := sum_fiber_sizes G A O
    have hNsum : (∑ a ∈ A, (N a).card) = (oneContact G A Y).card := sum_fiber_sizes G A Y
    have hNCap : (oneContact G A Y).card ≤ Y.card := card_filter_le _ _
    have hA8 : A.card = 8 := hv8
    have hInc := hCone.incidence
    change 33 ≤ G.degree p + (oneContact G A O).card at hInc
    omega
  obtain ⟨a, ha, hF5⟩ := hLarge
  have hNF : N a ⊆ F a := filter_subset_filter _ inter_subset_left
  have hN5 : (N a).card = 5 := by
    have := hWeight a ha
    have := card_le_card hNF
    omega
  have hEq := eq_of_subset_of_card_le hNF (by omega)
  have hFY : F a ⊆ Y := fun x hx => (mem_filter.mp (hEq.symm ▸ hx : x ∈ N a)).1
  have hFIn : F a ⊆ D ∪ W := by
    intro x hx
    obtain ⟨hxO, hxHP⟩ := mem_inter.mp (hFY hx)
    obtain ⟨hxH, hxP⟩ := mem_sdiff.mp hxHP
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxS, hxP⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxH, fun hxI =>
        (mem_insert.mp hxI).elim (fun he => (mem_sdiff.mp hxO).2 (he.symm ▸ hpA)) hxS⟩)
  have hNoBare (x : Fin 67) (hx : x ∈ F a) (y : Fin 67) (hy : y ∈ F a) : ¬ Bare G x y :=
    fun he => he.2 ⟨a, (fiber_contact hx).2.symm, (fiber_contact hy).2.symm⟩
  have hFromW (w : Fin 67) (hw : w ∈ W) : 2 ≤ bareContacts G D w := by
    have hwH := (mem_sdiff.mp hw).1
    have hwS : w ∉ S := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem h)
    have hwB : w ∉ bareRow G p := fun hm => hwS (mem_inter.mpr ⟨hm, hwH⟩)
    have hMin := hCross w (mem_sdiff.mpr ⟨hwH, fun h => (mem_insert.mp h).elim
      (fun e => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl e))) hwB⟩)
    have hEvery (x : Fin 67) (hx : x ∈ P) : ¬ Bare G w x := by
      intro he
      have hxS := hPSub hx
      have hxH := (mem_inter.mp hxS).2
      have hx7 : spokes G H x = 7 := (mem_filter.mp (mem_inter.mp (hP ▸ hx : x ∈ sevenHighs G H ∩ bareRow G p)).1).2
      have hGrade := c.sevenGrade x hxH hx7
      have hSplit := bare_grade_spoke_split (G := G) (H := H) x
      have hxp := (mem_filter.mp (mem_inter.mp hxS).1).2
      have hxp' : Bare G x p := ⟨hxp.1.symm, fun ⟨z, hzx, hzp⟩ => hxp.2 ⟨z, hzp, hzx⟩⟩
      have hxw : Bare G x w := ⟨he.1.symm, fun ⟨z, hzx, hzw⟩ => he.2 ⟨z, hzw, hzx⟩⟩
      have hSub : ({w,p} : Finset (Fin 67)) ⊆ H.filter (Bare G x) :=
        insert_subset (mem_filter.mpr ⟨hwH, hxw⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hp, hxp'⟩))
      have hwP : w ≠ p := fun h => (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl h))
      have hTwo := card_le_card hSub
      rw [card_insert_of_notMem (by simp [hwP]), card_singleton] at hTwo
      change 2 ≤ bareContacts G H x at hTwo
      omega
    have hKeep : S.filter (Bare G w) ⊆ D.filter (Bare G w) := fun x hx =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1,
        fun hxP => hEvery x hxP (mem_filter.mp hx).2⟩, (mem_filter.mp hx).2⟩
    exact hMin.trans (card_le_card hKeep)
  have hToW (x : Fin 67) (hx : x ∈ D) : bareContacts G W x ≤ 1 := by
    obtain ⟨hxS, hxP⟩ := mem_sdiff.mp hx
    have hxH := (mem_inter.mp hxS).2
    have hx6 := hDef x hxS hxP
    have hTop := c.highGrade x hxH
    have hx10 : bareDegree G x ≠ 10 := fun he => by have := c.tenSpokes x hxH he; omega
    have hx9 : bareDegree G x ≠ 9 := fun he => hxP (mem_filter.mpr ⟨hxH, c.grade_nine_six_pure hxH he hx6⟩)
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hxp := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hxp' : Bare G x p := ⟨hxp.1.symm, fun ⟨z, hzx, hzp⟩ => hxp.2 ⟨z, hzp, hzx⟩⟩
    have hpW : p ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hSub : insert p (W.filter (Bare G x)) ⊆ H.filter (Bare G x) :=
      insert_subset (mem_filter.mpr ⟨hp, hxp'⟩) (filter_subset_filter _ sdiff_subset)
    have hCount := card_le_card hSub
    rw [card_insert_of_notMem (fun h => hpW (mem_filter.mp h).1)] at hCount
    change bareContacts G W x + 1 ≤ bareContacts G H x at hCount
    omega
  let T := F a ∩ W
  let R := D \ F a
  have hBelow (w : Fin 67) (hw : w ∈ T) : 2 ≤ bareContacts G R w := by
    have hSub : D.filter (Bare G w) ⊆ R.filter (Bare G w) := fun x hx =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun h =>
        hNoBare w (mem_inter.mp hw).1 x h (mem_filter.mp hx).2⟩, (mem_filter.mp hx).2⟩
    exact (hFromW w (mem_inter.mp hw).2).trans (card_le_card hSub)
  have hAbove (x : Fin 67) (hx : x ∈ R) : bareContacts G T x ≤ 1 :=
    (card_le_card (filter_subset_filter _ (show T ⊆ W from inter_subset_right))).trans
      (hToW x (mem_sdiff.mp hx).1)
  have hLo := sum_le_sum hBelow
  have hHi := sum_le_sum hAbove
  rw [sum_const, smul_eq_mul, sum_bareContacts_comm] at hLo
  rw [sum_const, smul_eq_mul, mul_one] at hHi
  have hPartF := card_sdiff_add_card_inter (F a) W
  have hPartD := card_sdiff_add_card_inter D (F a)
  have hSame : F a \ W = D ∩ F a := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxF, hxW⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨(mem_union.mp (hFIn hxF)).resolve_right hxW, hxF⟩
    · intro hx
      obtain ⟨hxD, hxF⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxF, fun hw => (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_sdiff.mp hxD).1)⟩
  rw [hSame] at hPartF
  change (D ∩ F a).card + T.card = (F a).card at hPartF
  change R.card + (D ∩ F a).card = D.card at hPartD
  have hT0 : T.card = 0 := by omega
  have hFD : F a ⊆ D := fun x hx => (mem_union.mp (hFIn hx)).resolve_right fun hm =>
    (Nat.ne_of_gt (card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hm⟩⟩)) hT0
  have hI : G.IsIndepSet (F a : Finset (Fin 67)) := (bareNeighbors_independent G univ p).mono
    (coe_subset.mpr (hFD.trans (sdiff_subset.trans inter_subset_left)))
  obtain ⟨J, hJF, hJ3⟩ := exists_subset_card_eq (show 3 ≤ (F a).card by omega)
  exact hCone.no_triple a ha J hJ3 (fun x hx =>
    fiber_private (hJF hx) (mem_sdiff.mp (mem_filter.mp (hJF hx)).1).2) (hI.mono (coe_subset.mpr hJF))

#print axioms SevenContext.grade_nine_mate_profile
#print axioms SevenContext.grade_nine_mate_impossible

end Erdos151.Order67.TwelveHighEleven
