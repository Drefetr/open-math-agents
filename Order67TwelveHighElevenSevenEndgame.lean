import Order67TwelveHighElevenSevenConeLayout

/-! Exclude both private-fiber distributions and close the seven-spoke branch. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split)
open ManyHigh (bareRow)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem cone_fiber_bare_at_most_two {v p a : Fin 67} (hCone : ConeGeometry G H v p)
    (ha : a ∈ bareRow G v) (x : Fin 67) : bareContacts G (coneFiber G v a) x ≤ 2 := by
  by_contra! hBig
  let F := coneFiber G v a
  let S := F.filter (Bare G x)
  obtain ⟨T, hTS, hT3⟩ := exists_subset_card_eq (show 3 ≤ S.card by
    change 3 ≤ bareContacts G (coneFiber G v a) x
    omega)
  have hTF : T ⊆ F := hTS.trans (filter_subset _ _)
  have hT := (bareNeighbors_independent G F x).mono (coe_subset.mpr hTS)
  exact hCone.no_triple a ha T hT3 (fun w hw => cone_fiber_private (hTF hw)) hT

open Classical in
private theorem cone_fiber_center_excluded {v a : Fin 67} (hv8 : bareDegree G v = 8) :
    v ∉ coneFiber G v a := by
  intro h
  let B := bareRow G v
  have hOne : B.filter (G.Adj v) = {a} := (mem_filter.mp h).2
  have hAll : B.filter (G.Adj v) = B := filter_eq_self.mpr (fun _ (hw : _ ∈ B) => (mem_filter.mp hw).2.1)
  rw [hAll] at hOne
  have hB8 : B.card = 8 := hv8
  have hC := congrArg card hOne
  rw [card_singleton] at hC
  omega

open Classical in
private theorem cone_mate_fiber_no_bare {v p : Fin 67} (hCone : ConeGeometry G H v p)
    (hG : G.CliqueFree 4) (hpA : p ∈ bareRow G v) (hSize : 4 ≤ (coneFiber G v p).card) :
    ∀ x ∈ coneFiber G v p, ¬ Bare G p x := by
  intro x hx he
  let F := coneFiber G v p
  have hRest : 3 ≤ (F.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨T, hTF, hT3⟩ := exists_subset_card_eq hRest
  have hTri : ¬ G.IsClique T := fun hCl => hG _ (⟨by
      simpa using hCl.insert (a := p) (fun w hw _ =>
        (cone_fiber_private (mem_of_mem_erase (hTF hw))).2.1.symm), by
      have hpT : p ∉ T := fun hw => (cone_fiber_private (mem_of_mem_erase (hTF hw))).1 hpA
      rw [card_insert_of_notMem hpT, hT3]⟩ : G.IsNClique 4 (insert p T))
  obtain ⟨y,hy,z,hz,hyz,hMiss⟩ : ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ ¬ G.Adj y z := by
    by_contra! hAll
    exact hTri (fun y hy z hz hne => hAll y hy z hz hne)
  have hY := hTF hy
  have hZ := hTF hz
  have hXmiss (w : Fin 67) (hw : w ∈ F) : ¬ G.Adj x w := fun h =>
    he.2 ⟨w, (cone_fiber_private hw).2.1, h.symm⟩
  let J : Finset (Fin 67) := {x,y,z}
  have hJ3 : J.card = 3 := by simp [J, (ne_of_mem_erase hY).symm, (ne_of_mem_erase hZ).symm, hyz]
  have hJF : J ⊆ F := insert_subset hx (insert_subset (mem_of_mem_erase hY)
    (singleton_subset_iff.mpr (mem_of_mem_erase hZ)))
  have hJ : G.IsIndepSet J := by
    apply indep_insert_of_misses
    · exact indep_insert_of_misses (by simp) (fun _ hw => (mem_singleton.mp hw).symm ▸ hMiss)
    · exact fun w hw => hXmiss w (hJF (mem_insert_of_mem hw))
  exact hCone.no_triple p hpA J hJ3 (fun w hw => cone_fiber_private (hJF hw)) hJ

open Classical in
theorem SevenContext.seven_impossible_with_grade_eight (c : SevenContext G H) {v : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) : False := by
  obtain ⟨p, ⟨hCone⟩⟩ := c.grade_eight_seven_cone hv hv8 hv7
  obtain ⟨hp13,hFpPure,hCases⟩ := c.seven_cone_layout hv hv8 hv7 hCone
  obtain ⟨_, hpP, hPCap, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hp8 := c.grade_eight_seven_mate_grade_le_eight hv hv8 hv7 hCone
  have hpLoss := c.cone_mate_positive_loss hv hv8 hv7 hCone
  let A := bareRow G v
  let C := (lows H).filter (Bare G v)
  let Q := coneGainfulAnchors G H v
  let F := coneFiber G v
  let P := pureHighs G H
  have hQCard : Q.card = (coneGainfulAnchors G H v).card := rfl
  have hFpCard : (F p).card = (coneFiber G v p).card := rfl
  have hp := hCone.mate_mem
  have hpA : p ∈ A := by
    change p ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_self _ _
  have hVp := hCone.mate_bare.1.ne
  have hvPure : Pure G v := c.grade_eight_seven_pure hv hv8 hv7
  have hvP : v ∈ P := mem_filter.mpr ⟨hv,hvPure⟩
  have hFpH : F p ⊆ H := hFpPure.trans sdiff_subset
  have hFp4 : 4 ≤ (F p).card := by rcases hCases with h | h <;> omega
  have hQ1 : 0 < Q.card := by rcases hCases with h | h <;> omega
  have hLow (a : Fin 67) (ha : a ∈ Q) : a ∈ A ∧ a ≠ p := by
    have hC : a ∈ C := (mem_filter.mp ha).1
    exact ⟨by
        change a ∈ bareRow G v
        rw [hCone.row]
        exact mem_insert_of_mem hC,
      fun he => (mem_sdiff.mp (mem_filter.mp hC).1).2 (he.symm ▸ hp)⟩
  obtain ⟨a,ha⟩ := card_pos.mp hQ1
  obtain ⟨haA,hap⟩ := hLow a ha
  obtain ⟨q,x,y,hqx,hqy,hxy,hFa,hqP,hxH,hyH,hxyEdge⟩ := c.gainful_low_cone_fiber hv hv8 hv7 hCone
    haA hap (mem_filter.mp ha).2
  have hFa3 : (F a).card = 3 := by
    change (coneFiber G v a).card = 3
    rw [hFa]; simp [hqx,hqy,hxy]
  have hFaH : F a ⊆ H := by
    change coneFiber G v a ⊆ H
    rw [hFa]
    exact insert_subset (mem_filter.mp hqP).1 (insert_subset (mem_sdiff.mp hxH).1
      (singleton_subset_iff.mpr (mem_sdiff.mp hyH).1))
  have hDis : Disjoint (F p) (F a) := cone_fiber_disjoint hap.symm
  have hpFs (b : Fin 67) : p ∉ F b := fun h => (cone_fiber_private h).1 hpA
  have hvFs (b : Fin 67) : v ∉ F b := cone_fiber_center_excluded hv8
  let U := F p ∪ F a
  let R := H \ insert p (insert v U)
  have hU : U ⊆ H := union_subset hFpH hFaH
  have hpU : p ∉ U := fun h => (mem_union.mp h).elim (hpFs p) (hpFs a)
  have hvU : v ∉ U := fun h => (mem_union.mp h).elim (hvFs p) (hvFs a)
  have hUCount : U.card = (F p).card + 3 := by
    change (F p ∪ F a).card = (F p).card + 3
    rw [card_union_of_disjoint hDis,hFa3]
  have hRCount : R.card + (F p).card = 7 := by
    have hPart := card_sdiff_add_card_eq_card (insert_subset hp (insert_subset hv hU))
    change R.card + (insert p (insert v U)).card = H.card at hPart
    rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hVp.symm hpU), card_insert_of_notMem hvU,
      hUCount, c.twelve] at hPart
    omega
  have hRThree : Q.card = 2 → ∃ b ∈ Q, b ≠ a ∧ R = F b := by
    intro hQ2
    have h1 : (Q.erase a).card = 1 := by rw [card_erase_of_mem ha,hQ2]
    obtain ⟨b,hb⟩ := card_eq_one.mp h1
    have hbE : b ∈ Q.erase a := by rw [hb]; exact mem_singleton_self _
    have hbQ := mem_of_mem_erase hbE
    have hba := ne_of_mem_erase hbE
    obtain ⟨hbA,hbp⟩ := hLow b hbQ
    have hbF := (mem_filter.mp hbQ).2
    obtain ⟨r,u,w,hrU,hrW,huW,hEq,hrP,huH,hwH,_⟩ := c.gainful_low_cone_fiber hv hv8 hv7 hCone hbA hbp hbF
    have hF3 : (F b).card = 3 := by
      change (coneFiber G v b).card = 3
      rw [hEq]; simp [hrU,hrW,huW]
    have hFH : F b ⊆ H := by
      change coneFiber G v b ⊆ H
      rw [hEq]
      exact insert_subset (mem_filter.mp hrP).1 (insert_subset (mem_sdiff.mp huH).1
        (singleton_subset_iff.mpr (mem_sdiff.mp hwH).1))
    have hSub : F b ⊆ R := by
      intro z hz
      refine mem_sdiff.mpr ⟨hFH hz, ?_⟩
      intro hm
      rcases mem_insert.mp hm with rfl | hm
      · exact hpFs b hz
      rcases mem_insert.mp hm with rfl | hm
      · exact hvFs b hz
      rcases mem_union.mp hm with hpF | haF
      · exact disjoint_left.mp (cone_fiber_disjoint hbp) hz hpF
      · exact disjoint_left.mp (cone_fiber_disjoint hba) hz haF
    have hpF4 : (F p).card = 4 := by rcases hCases with h | h <;> omega
    exact ⟨b,hbQ,hba,(eq_of_subset_of_card_le hSub (by omega)).symm⟩
  have hRestBare (z : Fin 67) : bareContacts G R z ≤ 2 := by
    rcases hCases with h | h
    · have hR2 : R.card = 2 := by omega
      exact (card_filter_le _ _).trans hR2.le
    · obtain ⟨b,hb,_,hEq⟩ := hRThree h.1
      rw [hEq]
      exact cone_fiber_bare_at_most_two hCone (hLow b hb).1 z
  have hFpBare : ∀ z, bareContacts G (F p) z ≤ 2 := fun z =>
    cone_fiber_bare_at_most_two hCone hpA z
  have hFaBare : ∀ z, bareContacts G (F a) z ≤ 2 := fun z =>
    cone_fiber_bare_at_most_two hCone haA z
  have hQDeg (z : Fin 67) (hz : z ∈ F a) : bareContacts G H z ≤ 4 := by
    have hzP : ¬ Bare G z p := fun h => (cone_fiber_private hz).2.2 p hpA hap.symm h.1
    have hzV : ¬ Bare G z v := fun he =>
      (hpFs a) (hCone.unique_mate z (hFaH hz) ⟨he.1.symm, fun ⟨w,hwv,hwz⟩ => he.2 ⟨w,hwz,hwv⟩⟩ ▸ hz)
    have hSub : H.filter (Bare G z) ⊆ (F p).filter (Bare G z) ∪ R.filter (Bare G z) := by
      intro w hw
      obtain ⟨hwH,he⟩ := mem_filter.mp hw
      by_cases hwP : w ∈ F p
      · exact mem_union_left _ (mem_filter.mpr ⟨hwP,he⟩)
      have hwF : w ∉ F a := fun hm => he.2 ⟨a,(cone_fiber_private hz).2.1.symm,(cone_fiber_private hm).2.1.symm⟩
      have hwR : w ∈ R := by
        refine mem_sdiff.mpr ⟨hwH,?_⟩
        intro hm
        rcases mem_insert.mp hm with rfl | hm
        · exact hzP he
        rcases mem_insert.mp hm with rfl | hm
        · exact hzV he
        exact (mem_union.mp hm).elim hwP hwF
      exact mem_union_right _ (mem_filter.mpr ⟨hwR,he⟩)
    have hB := (card_le_card hSub).trans (card_union_le _ _)
    change bareContacts G H z ≤ bareContacts G (F p) z + bareContacts G R z at hB
    have := hFpBare z
    have := hRestBare z
    omega
  have hRDeg (z : Fin 67) (hz : z ∈ R) : bareContacts G H z ≤ 6 := by
    have hzH := (mem_sdiff.mp hz).1
    have hzP : z ≠ p := fun h => (mem_sdiff.mp hz).2 (mem_insert.mpr (Or.inl h))
    have hzV : ¬ Bare G z v := fun he => hzP (hCone.unique_mate z hzH
      ⟨he.1.symm, fun ⟨w,hwv,hwz⟩ => he.2 ⟨w,hwz,hwv⟩⟩)
    by_cases hSecond : Q.card = 2
    · obtain ⟨b,hb,hba,hEq⟩ := hRThree hSecond
      have hzF : z ∈ F b := hEq ▸ hz
      obtain ⟨hbA,hbp⟩ := hLow b hb
      have hzP' : ¬ Bare G z p := fun h => (cone_fiber_private hzF).2.2 p hpA hbp.symm h.1
      have hSub : H.filter (Bare G z) ⊆ (F p).filter (Bare G z) ∪ (F a).filter (Bare G z) := by
        intro w hw
        obtain ⟨hwH,he⟩ := mem_filter.mp hw
        by_cases hpF : w ∈ F p
        · exact mem_union_left _ (mem_filter.mpr ⟨hpF,he⟩)
        by_cases haF : w ∈ F a
        · exact mem_union_right _ (mem_filter.mpr ⟨haF,he⟩)
        have hwR : w ∈ R := by
          refine mem_sdiff.mpr ⟨hwH,?_⟩
          intro hm
          rcases mem_insert.mp hm with rfl | hm
          · exact hzP' he
          rcases mem_insert.mp hm with rfl | hm
          · exact hzV he
          exact (mem_union.mp hm).elim hpF haF
        have hwF : w ∈ F b := hEq ▸ hwR
        exact (he.2 ⟨b,(cone_fiber_private hzF).2.1.symm,(cone_fiber_private hwF).2.1.symm⟩).elim
      have hB := (card_le_card hSub).trans (card_union_le _ _)
      change bareContacts G H z ≤ bareContacts G (F p) z + bareContacts G (F a) z at hB
      have := hFpBare z
      have := hFaBare z
      omega
    have hR2 : R.card = 2 := by rcases hCases with h | h <;> omega
    have hSub : H.filter (Bare G z) ⊆ insert p
        (((F p).filter (Bare G z) ∪ (F a).filter (Bare G z)) ∪ (R.erase z).filter (Bare G z)) := by
      intro w hw
      obtain ⟨hwH,he⟩ := mem_filter.mp hw
      by_cases hwp : w = p
      · exact mem_insert.mpr (Or.inl hwp)
      by_cases hpF : w ∈ F p
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpF,he⟩)))
      by_cases haF : w ∈ F a
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨haF,he⟩)))
      have hwR : w ∈ R := by
        refine mem_sdiff.mpr ⟨hwH,?_⟩
        intro hm
        rcases mem_insert.mp hm with h | hm
        · exact hwp h
        rcases mem_insert.mp hm with rfl | hm
        · exact hzV he
        exact (mem_union.mp hm).elim hpF haF
      exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨he.1.ne.symm,hwR⟩,he⟩))
    have hB := (card_le_card hSub).trans (card_insert_le _ _)
    have hU1 := card_union_le ((F p).filter (Bare G z) ∪ (F a).filter (Bare G z))
      ((R.erase z).filter (Bare G z))
    have hU2 := card_union_le ((F p).filter (Bare G z)) ((F a).filter (Bare G z))
    have hSmall := card_filter_le (R.erase z) (Bare G z)
    rw [card_erase_of_mem hz,hR2] at hSmall
    change _ ≤ bareContacts G (F p) z + bareContacts G (F a) z at hU2
    change bareContacts G H z ≤ _ at hB
    have := hFpBare z
    have := hFaBare z
    omega
  have hNoTen (w : Fin 67) (hw : w ∈ H) : bareDegree G w ≤ 9 := by
    have hTop := c.highGrade w hw
    by_contra! hBig
    have hw10 : bareDegree G w = 10 := by omega
    have hw3 := c.grade_ten_spokes_le_three_with_eight_seven hv hv8 hv7 hCone hw hw10
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hwP : w ∈ P := mem_filter.mpr ⟨hw,c.grade_ten_pure_of_pure_cap hPCap hw hw10⟩
    by_cases hwp : w = p
    · exact hpP (hwp ▸ hwP)
    by_cases hwv : w = v
    · rw [hwv] at hw10
      omega
    by_cases hwFp : w ∈ F p
    · exact (mem_sdiff.mp (hFpPure hwFp)).2 hwP
    by_cases hwFa : w ∈ F a
    · have := hQDeg w hwFa
      omega
    have hwR : w ∈ R := mem_sdiff.mpr ⟨hw,fun h => (mem_insert.mp h).elim hwp (fun h =>
      (mem_insert.mp h).elim hwv (fun h => (mem_union.mp h).elim hwFp hwFa))⟩
    have := hRDeg w hwR
    omega
  have hqF : q ∈ F a := by
    change q ∈ coneFiber G v a
    rw [hFa]
    exact mem_insert_self _ _
  have hxF : x ∈ F a := by
    change x ∈ coneFiber G v a
    rw [hFa]
    exact mem_insert_of_mem (mem_insert_self _ _)
  have hqH := (mem_filter.mp hqP).1
  have hxH' := (mem_sdiff.mp hxH).1
  have hqX : ¬ G.Adj q x := pure_cone_fiber_isolated hqF hxF (mem_filter.mp hqP).2
  obtain ⟨I, ⟨hI⟩⟩ := c.cone_low_pair_successor hv hv8 hv7 hCone hp8 hPCap haA hap hqH hxH'
    (cone_fiber_private hqF) (cone_fiber_private hxF) hqx hqX (hNoTen q hqH) (hNoTen x hxH')
  have hpq : p ≠ q := fun h => hpFs a (h.symm ▸ hqF)
  have hpx : p ≠ x := fun h => hpFs a (h.symm ▸ hxF)
  obtain ⟨r,s,hrs,hr,hs,hGrade,hLoss⟩ := hI.new_partners hpq hpx hqx
  have hpI : p ∈ I := (mem_inter.mp (hI.held (mem_insert_self _ _))).1
  have hxI : x ∈ I := (mem_inter.mp (hI.held (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).1
  have hEntrant (w : Fin 67) (hw : w ∈ (I ∩ H) \ {p,q,x}) : w ∈ R := by
    obtain ⟨hwI,hwOld⟩ := mem_sdiff.mp hw
    obtain ⟨hwI,hwH⟩ := mem_inter.mp hwI
    refine mem_sdiff.mpr ⟨hwH,?_⟩
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact hwOld (mem_insert_self _ _)
    rcases mem_insert.mp h with rfl | h
    · exact hI.indep hwI hpI hVp hCone.mate_bare.1
    rcases mem_union.mp h with h | h
    · have he := (cone_fiber_private h).2.1
      exact hI.indep hwI hpI he.ne he
    change w ∈ coneFiber G v a at h
    rw [hFa] at h
    rcases mem_insert.mp h with rfl | h
    · exact hwOld (mem_insert_of_mem (mem_insert_self _ _))
    rcases mem_insert.mp h with rfl | h
    · exact hwOld (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    rw [mem_singleton.mp h] at hwI
    exact hI.indep hxI hwI hxy hxyEdge
  have hrR := hEntrant r hr
  have hsR := hEntrant s hs
  have hpBare : H.filter (Bare G p) = {v} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwH,he⟩ := mem_filter.mp hw
      apply mem_singleton.mpr
      by_contra hwv
      have hwp : w ≠ p := he.1.ne.symm
      by_cases hwFp : w ∈ F p
      · exact cone_mate_fiber_no_bare hCone c.fourFree hpA hFp4 w hwFp he
      by_cases hwFa : w ∈ F a
      · exact (cone_fiber_private hwFa).2.2 p hpA hap.symm he.1.symm
      have hwR : w ∈ R := mem_sdiff.mpr ⟨hwH,fun h => (mem_insert.mp h).elim hwp (fun h =>
        (mem_insert.mp h).elim hwv (fun h => (mem_union.mp h).elim hwFp hwFa))⟩
      rcases hCases with h | h
      · have hR2 : R.card = 2 := by omega
        have hSub : ({r,s} : Finset (Fin 67)) ⊆ R := insert_subset hrR (singleton_subset_iff.mpr hsR)
        have hREq := eq_of_subset_of_card_le hSub (by simp [hR2,hrs])
        rw [← hREq] at hwR
        have hwI : w ∈ I := (mem_insert.mp hwR).elim
          (fun h => h.symm ▸ (mem_inter.mp (mem_sdiff.mp hr).1).1)
          (fun h => (mem_singleton.mp h).symm ▸ (mem_inter.mp (mem_sdiff.mp hs).1).1)
        exact hI.indep hpI hwI he.1.ne he.1
      · obtain ⟨b,hb,_,hEq⟩ := hRThree h.1
        have hwF : w ∈ F b := hEq ▸ hwR
        exact (cone_fiber_private hwF).2.2 p hpA (hLow b hb).2.symm he.1.symm
    · intro hw
      rw [mem_singleton.mp hw]
      exact mem_filter.mpr ⟨hv,⟨hCone.mate_bare.1.symm, fun ⟨w,hwp,hwv⟩ => hCone.mate_bare.2 ⟨w,hwv,hwp⟩⟩⟩
  have hpCount : bareContacts G H p = 1 := by
    change (H.filter (Bare G p)).card = 1
    rw [hpBare,card_singleton]
  have hpSplit := bare_grade_spoke_split (G := G) (H := H) p
  have hp7 : bareDegree G p ≤ 7 := by
    by_contra! hBig
    have h8 : bareDegree G p = 8 := by omega
    have h7 : spokes G H p = 7 := by omega
    exact hpP (mem_filter.mpr ⟨hp,c.grade_eight_seven_pure hp h8 h7⟩)
  have hrH := (mem_inter.mp (mem_sdiff.mp hr).1).2
  have hsH := (mem_inter.mp (mem_sdiff.mp hs).1).2
  have hGR := hI.grade_sum
  rw [← hGrade] at hGR
  have hLS := hI.loss
  rw [← hLoss] at hLS
  have hQ9 := hNoTen q hqH
  have hX9 := hNoTen x hxH'
  have hR9 := hNoTen r hrH
  have hS9 := hNoTen s hsH
  have hQraw := c.raw_term hqH
  have hXraw := c.nonpure_raw_term hxH' (mem_sdiff.mp hxH).2
  have hRraw := c.raw_term hrH
  have hSraw := c.raw_term hsH
  have hXcost : bareDegree G x ≤ 8 ∨ 3 ≤ 7 - spokes G H x := by
    by_cases hb : bareDegree G x = 9
    · exact Or.inr (c.nonpure_grade_nine_cost hv hv8 hv7 hCone hxH' (mem_sdiff.mp hxH).2 hb)
    · exact Or.inl (by omega)
  have hp7' : bareDegree G p = 7 := by rcases hXcost with hx | hx <;> omega
  have hp6 : spokes G H p = 6 := by omega
  let M := nonbareOrdinary G p
  have hM6 : M.card = 6 := by
    have hM := nonbare_ord_card (G := G) p
    change M.card + bareDegree G p = G.degree p at hM
    omega
  have hTri := nonbare_ord_no_triangle c.fourFree p
  obtain ⟨T,hTM,hT3,hTI⟩ : ∃ T ⊆ M, T.card = 3 ∧ G.IsIndepSet T := by
    by_contra hNo
    have hSmall (T : Finset (Fin 67)) (hTM : T ⊆ M) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
      by_contra! hBig
      obtain ⟨S,hST,hS3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
      exact hNo ⟨S,hST.trans hTM,hS3,hT.mono (coe_subset.mpr hST)⟩
    have hCap := triangleFree_independentTwo_card_le_five hTri hSmall
    change M.card ≤ 5 at hCap
    omega
  let B := bareRow G p
  obtain ⟨hJ,hDis⟩ := bare_row_union_nonbare_independent hTI hTM
  have hJ10 : (B ∪ T).card = 10 := by
    rw [card_union_of_disjoint hDis,show B.card = 7 from hp7',hT3]
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hKeep
  have hMon : bareContacts G (B \ H) p ≤
      bareContacts G ((bareRow G p ∪ T) \ H) p :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ subset_union_left))
  exact c.no_ten_retaining_six hp hJ hJ10 (by omega)

open Classical in
theorem Context.seven_spokes_impossible (c : Context G H) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) : False := by
  let seven := c.seven_context hSpokes hv hv7
  by_cases hC : ∃ w ∈ sevenHighs G H, bareDegree G w = 8
  · obtain ⟨w,hw,hw8⟩ := hC
    exact seven.seven_impossible_with_grade_eight (mem_filter.mp hw).1 hw8 (mem_filter.mp hw).2
  · exact seven.seven_impossible_without_grade_eight (fun w hw => by
      have hCap := seven.sevenGrade w (mem_filter.mp hw).1 (mem_filter.mp hw).2
      have hNe : bareDegree G w ≠ 8 := fun he => hC ⟨w,hw,he⟩
      omega) hv hv7

#print axioms Context.seven_spokes_impossible

end Erdos151.Order67.TwelveHighEleven
