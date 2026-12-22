import Order67ThirteenHighTenSevenGradeEightDegree
import Order67TwelveHighElevenSevenConeGradeNine
import Order67ThirteenHighTenSlotEquality
import Order67ThirteenHighTenNineSixPurity

/-! A bare-degree-nine mate of a `(7,8)` high has ordinary degree exactly eleven. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_contact fiber_private oneContact ordinaryContacts sum_fiber_sizes swap_two)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_grade_eight_mate_degree_eq_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9) : G.degree u = 11 := by
  classical
  have hLower := thirteen_ten_seven_spoke_grade_eight_degree_ge_eleven
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv
  let M := Erdos151.Order67.TwelveHighEleven.nonbareOrdinary G u
  have hMCount := Erdos151.Order67.TwelveHighEleven.nonbare_ord_card (G := G) u
  have hMCount' : M.card + 9 = G.degree u := by
    simpa [M, hbu] using hMCount
  have hMNoTriangle :=
    Erdos151.Order67.TwelveHighEleven.nonbare_ord_no_triangle (G := G) hG u
  have hMclique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hxyAdj
    let T : Finset (Fin 67) := insert x {y}
    have hTind : G.IsIndepSet T := by
      intro a ha b hb hab hAdj
      change a ∈ insert x ({y} : Finset (Fin 67)) at ha
      change b ∈ insert x ({y} : Finset (Fin 67)) at hb
      rcases Finset.mem_insert.mp ha with hax | ha
      · subst a
        rcases Finset.mem_insert.mp hb with hbx | hb
        · exact hab hbx.symm
        · have hby : b = y := Finset.mem_singleton.mp hb
          subst b
          exact hxyAdj hAdj
      · have hay : a = y := Finset.mem_singleton.mp ha
        subst a
        rcases Finset.mem_insert.mp hb with hbx | hb
        · subst b
          exact hxyAdj hAdj.symm
        · have hby : b = y := Finset.mem_singleton.mp hb
          subst b
          exact hab rfl
    have hTsub : T ⊆ M := by
      intro z hz
      change z ∈ insert x ({y} : Finset (Fin 67)) at hz
      rcases Finset.mem_insert.mp hz with hzx | hz
      · subst z
        exact hx
      · have hzy : z = y := Finset.mem_singleton.mp hz
        subst z
        exact hy
    obtain ⟨hUnionInd, hDisjoint⟩ :=
      Erdos151.Order67.TwelveHighEleven.bare_row_union_nonbare_independent
        (G := G) hTind hTsub
    have hUnionCard : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card = 11 := by
      rw [card_union_of_disjoint hDisjoint,
        Erdos151.Order67.TwelveHighUpper.bare_row_card, hbu]
      simp [T, hxy]
    have hBound : (Erdos151.Order67.ManyHigh.bareRow G u ∪ T).card ≤ G.indepNum :=
      hUnionInd.card_le_indepNum
    rw [hAlpha] at hBound
    omega
  have hMle : M.card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨T, hTM, hT3⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hTclique : G.IsNClique 3 T := ⟨hMclique.subset (coe_subset.mpr hTM), hT3⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, hEq⟩ := is3Clique_iff.mp hTclique
    exact hMNoTriangle (coe_subset.mpr hTM) hTclique
  omega

#print axioms thirteen_ten_grade_eight_mate_degree_eq_eleven

open Classical in
theorem thirteen_ten_grade_eight_twelve_low_slot_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : 12 ≤ ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card) :
    let A := univ.filter (Bare G v)
    let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
    let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
    (∑ a ∈ A, L a) = 12 ∧ (A.filter (fun a => L a = 0)).card = 2 ∧
      ∀ a ∈ A, U a = if L a = 0 then 5 else 0 := by
  classical
  let A := univ.filter (Bare G v)
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have hFPart (a : Fin 67) : (fiber G A (univ \ A) a).card = L a + U a := by
    have hEq : fiber G A (univ \ A) a =
        fiber G A (lows H \ A) a ∪ fiber G A (H \ A) a := by
      ext x
      simp only [fiber, lows, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
      tauto
    have hDisj : Disjoint (fiber G A (lows H \ A) a) (fiber G A (H \ A) a) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
        (mem_sdiff.mp (mem_filter.mp hy).1).1
    rw [hEq, card_union_of_disjoint hDisj]
  have hPrivEq : (oneContact G A (univ \ A)).card = ∑ a ∈ A, (L a + U a) := by
    rw [← sum_fiber_sizes G A (univ \ A)]
    exact sum_congr rfl (fun a _ => hFPart a)
  have hPrivate : 22 ≤ (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
    have hDegree := thirteen_ten_grade_eight_mate_degree_eq_eleven
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
    have hLower := thirteen_ten_seven_spoke_grade_eight_private_lower
      hG hNo14 hAlpha hLow hB hv hu hc hbv huv
    rw [hDegree] at hLower
    have hEqSum : (∑ a ∈ A, (L a + U a)) =
        (∑ a ∈ A, L a) + ∑ a ∈ A, U a := sum_add_distrib
    rw [hPrivEq, hEqSum] at hLower
    omega
  have hSlots := thirteen_ten_seven_spoke_grade_eight_high_slots
    hG hNo14 hAlpha hLow hB hv hu hc hbv huv
  have hSlots' : (∀ a ∈ A, L a ≤ 2) ∧
      (∀ a ∈ A, L a = 2 → U a = 0) ∧
      (∀ a ∈ A, L a = 1 → U a ≤ 2) ∧
      (∀ a ∈ A, L a = 0 → U a ≤ 5) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simpa [A, L] using hSlots.1 a (by simpa [A] using ha)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.1 a (by simpa [A] using ha) (by simpa [L] using hLa)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.2.1 a (by simpa [A] using ha) (by simpa [L] using hLa)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.2.2 a (by simpa [A] using ha) (by simpa [L] using hLa)
  obtain ⟨hL2, hU0, hU1, hU5⟩ := hSlots'
  have hProfile := thirteen_ten_twelve_private_lows_slot_equality
    A L U hA8 hL2 hU0 hU1 hU5 (by simpa [A, L] using hLowPriv) hPrivate
  simpa [A, L, U] using hProfile

#print axioms thirteen_ten_grade_eight_twelve_low_slot_profile

open Classical in
theorem thirteen_ten_grade_eight_mate_high_private_fiber_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u) :
    (fiber G (univ.filter (Bare G v)) (H \ univ.filter (Bare G v)) u).card ≤ 2 := by
  classical
  let A := univ.filter (Bare G v)
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have hAind : G.IsIndepSet A := by
    intro a ha b hb hab hAdj
    exact (mem_filter.mp ha).2.2 ⟨b, (mem_filter.mp hb).2.1.symm, hAdj.symm⟩
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ u, huv⟩
  have hvA : v ∉ A := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hbc : bareContacts G H v = 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hAH : A ∩ H = {u} := by
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext z
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    have hcard : (H.filter (Bare G v)).card = 1 := by simpa [bareContacts] using hbc
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have huMem : u ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hu, huv⟩
    rw [hw] at huMem
    have huw : u = w := mem_singleton.mp huMem
    rw [hw, ← huw]
  have hEraseH : A.erase u ∩ H = ∅ := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzErase, hzH⟩ := mem_inter.mp hz
      obtain ⟨hzu, hzA⟩ := mem_erase.mp hzErase
      have hz' : z ∈ A ∩ H := mem_inter.mpr ⟨hzA, hzH⟩
      rw [hAH] at hz'
      exact False.elim (hzu (mem_singleton.mp hz'))
    · intro hz
      simp at hz
  have hvNotFiber : v ∉ fiber G A (H \ A) u := by
    intro hvf
    have hPriv : OrdinaryPrivateAt G A u v := fiber_private hvf hvA
    have hErasePos : 0 < (A.erase u).card := by rw [card_erase_of_mem huA, hA8]; omega
    obtain ⟨a, ha⟩ := card_pos.mp hErasePos
    have hvAdjA : G.Adj v a := (mem_filter.mp (mem_of_mem_erase ha)).2.1
    exact hPriv.2.2 a (mem_of_mem_erase ha) (ne_of_mem_erase ha) hvAdjA
  have hFiberClique : G.IsClique
      ((fiber G A (H \ A) u : Finset (Fin 67)) : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    have hxOut : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hXPriv := fiber_private hx hxOut
    have hYPriv := fiber_private hy hyOut
    obtain ⟨hI, hIcard⟩ := swap_two hAind huA hXPriv hYPriv hxy hNot
    let I := insert x (insert y (A.erase u))
    have hI9 : I.card = 9 := by
      change (insert x (insert y (A.erase u))).card = 9
      rw [hIcard, hA8]
    have hvNotI : v ∉ I := by
      intro hvI
      rcases mem_insert.mp hvI with h | hvI
      · exact hvNotFiber (h ▸ hx)
      rcases mem_insert.mp hvI with h | hvI
      · exact hvNotFiber (h ▸ hy)
      · exact hvA (mem_of_mem_erase hvI)
    have hWidth : (I ∩ H).card ≤ 2 := by
      have hsub : I ∩ H ⊆ ({x, y} : Finset (Fin 67)) := by
        intro z hz
        obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzI with hzX | hzI
        · rw [hzX]
          exact mem_insert_self x {y}
        rcases mem_insert.mp hzI with hzY | hzA
        · rw [hzY]
          exact mem_insert_of_mem (mem_singleton_self y)
        · have hzEmpty : z ∈ A.erase u ∩ H := mem_inter.mpr ⟨hzA, hzH⟩
          rw [hEraseH] at hzEmpty
          simp at hzEmpty
      have hcard := card_le_card hsub
      simpa [hxy] using hcard
    have hKeep : 7 ≤ bareContacts G I v := by
      have hsub : A.erase u ⊆ I.filter (Bare G v) := by
        intro z hz
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
          (mem_filter.mp (mem_of_mem_erase hz)).2⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem huA, hA8] at hcard
      simpa [bareContacts] using hcard
    exact thirteen_ten_nine_impossible_w2_k7 hG hNo14 hAlpha hLow hB hI hI9 hvNotI hWidth hKeep
  have hNoTriangle : G.CliqueFreeOn
      (fiber G A (H \ A) u : Set (Fin 67)) 3 := by
    intro T hTF hT
    obtain ⟨a, b, c, hab, hac, hbc', hEq⟩ := is3Clique_iff.mp hT
    have haF : a ∈ fiber G A (H \ A) u := hTF (by rw [hEq]; simp)
    have hbF : b ∈ fiber G A (H \ A) u := hTF (by rw [hEq]; simp)
    have hcF : c ∈ fiber G A (H \ A) u := hTF (by rw [hEq]; simp)
    have hN : G.IsNClique 3 (insert a (insert b {c} : Finset (Fin 67))) :=
      is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc', rfl⟩
    exact hG _ (hN.insert (a := u) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with hza | hz
      · simpa [hza] using (fiber_contact haF).2.symm
      · rcases Finset.mem_insert.mp hz with hzb | hz
        · simpa [hzb] using (fiber_contact hbF).2.symm
        · have hzc : z = c := Finset.mem_singleton.mp hz
          simpa [hzc] using (fiber_contact hcF).2.symm))
  by_contra! hLarge
  have hLarge' : 3 ≤ (fiber G A (H \ A) u).card := by simpa [A] using (by omega : 3 ≤
    (fiber G (univ.filter (Bare G v)) (H \ univ.filter (Bare G v)) u).card)
  obtain ⟨T, hTF, hT3⟩ := exists_subset_card_eq hLarge'
  have hTclique : G.IsNClique 3 T := ⟨hFiberClique.subset (coe_subset.mpr hTF), hT3⟩
  exact hNoTriangle (coe_subset.mpr hTF) hTclique

#print axioms thirteen_ten_grade_eight_mate_high_private_fiber_le_two

open Classical in
theorem thirteen_ten_eleven_low_slot_profile {ι : Type*} (A : Finset ι)
    (L U : ι → ℕ) (u : ι) (hA : A.card = 8) (hu : u ∈ A)
    (hL : ∀ i ∈ A, L i ≤ 2)
    (hU0 : ∀ i ∈ A, L i = 2 → U i = 0)
    (hU1 : ∀ i ∈ A, L i = 1 → U i ≤ 2)
    (hU5 : ∀ i ∈ A, L i = 0 → U i ≤ 5)
    (hLow : ∑ i ∈ A, L i = 11) (hTotal : 22 ≤ (∑ i ∈ A, L i) + ∑ i ∈ A, U i)
    (hUu : U u ≤ 2) :
    let e := (A.filter (fun i => L i = 0)).card
    (1 ≤ e ∧ e ≤ 2) ∧
      (e = 1 → (∑ i ∈ A, U i) = 11) ∧
      (e = 2 → 11 ≤ ∑ i ∈ A, U i ∧ ∑ i ∈ A, U i ≤ 12) ∧ L u ≠ 0 := by
  classical
  let e := (A.filter (fun i => L i = 0)).card
  let o := (A.filter (fun i => L i = 1)).card
  have hE : (∑ i ∈ A, (if L i = 0 then 1 else 0 : ℕ)) = e := by
    rw [← sum_filter]
    simp [e]
  have hO : (∑ i ∈ A, (if L i = 1 then 1 else 0 : ℕ)) = o := by
    rw [← sum_filter]
    simp [o]
  have hTerm (i : ι) (hi : i ∈ A) :
      L i + 2 * (if L i = 0 then 1 else 0) + (if L i = 1 then 1 else 0) = 2 := by
    by_cases h0 : L i = 0
    · simp [h0]
    by_cases h1 : L i = 1
    · simp [h1]
    · have h2 : L i = 2 := by have := hL i hi; omega
      simp [h2]
  have hBalance : (∑ i ∈ A, L i) + 2 * e + o = 16 := by
    have hSum : (∑ i ∈ A, (L i + 2 * (if L i = 0 then 1 else 0) +
        (if L i = 1 then 1 else 0))) = 16 := by
      rw [sum_congr rfl hTerm]
      simp [hA]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hE, hO] at hSum
    exact hSum
  have heo : 2 * e + o = 5 := by rw [hLow] at hBalance; omega
  let C (i : ι) := 5 * (if L i = 0 then 1 else 0) +
    2 * (if L i = 1 then 1 else 0)
  have hEach (i : ι) (hi : i ∈ A) : U i ≤ C i := by
    by_cases h0 : L i = 0
    · simpa [C, h0] using hU5 i hi h0
    by_cases h1 : L i = 1
    · simpa [C, h0, h1] using hU1 i hi h1
    · have h2 : L i = 2 := by have := hL i hi; omega
      simp [C, h2, hU0 i hi h2]
  have hCap : (∑ i ∈ A, C i) = 5 * e + 2 * o := by
    unfold C
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hE, hO]
  have hUsumLe : (∑ i ∈ A, U i) ≤ 5 * e + 2 * o := by
    have := sum_le_sum (s := A) hEach
    rw [hCap] at this
    exact this
  have hUsumGe : 11 ≤ ∑ i ∈ A, U i := by rw [hLow] at hTotal; omega
  have heLe : e ≤ 2 := by omega
  have heGe : 1 ≤ e := by omega
  have hUsumLe' : (∑ i ∈ A, U i) ≤ 10 + e := by omega
  have hE1 : e = 1 → (∑ i ∈ A, U i) = 11 := by intro h; omega
  have hE2 : e = 2 → 11 ≤ ∑ i ∈ A, U i ∧ ∑ i ∈ A, U i ≤ 12 := by
    intro h
    constructor <;> omega
  have hLu : L u ≠ 0 := by
    intro hL0u
    have hCu : C u = 5 := by simp [C, hL0u]
    have hCutU := sum_erase_add A U hu
    have hCutC := sum_erase_add A C hu
    have hRest := sum_le_sum (s := A.erase u)
      (fun i hi => hEach i (mem_of_mem_erase hi))
    have hSmall : (∑ i ∈ A, U i) ≤ 2 + ((∑ i ∈ A, C i) - 5) := by omega
    have : (∑ i ∈ A, U i) ≤ 9 := by rw [hCap] at hSmall; omega
    omega
  refine ⟨⟨heGe, heLe⟩, hE1, hE2, hLu⟩

#print axioms thirteen_ten_eleven_low_slot_profile

open Classical in
theorem thirteen_ten_grade_eight_eleven_low_slot_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card = 11) :
    let A := univ.filter (Bare G v)
    let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
    let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
    let e := (A.filter (fun a => L a = 0)).card
    (1 ≤ e ∧ e ≤ 2) ∧ (e = 1 → (∑ a ∈ A, U a) = 11) ∧
      (e = 2 → 11 ≤ ∑ a ∈ A, U a ∧ ∑ a ∈ A, U a ≤ 12) ∧ L u ≠ 0 := by
  classical
  let A := univ.filter (Bare G v)
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  let e := (A.filter (fun a => L a = 0)).card
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have hPrivate : 22 ≤ (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
    have hDegree := thirteen_ten_grade_eight_mate_degree_eq_eleven
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
    have hLower := thirteen_ten_seven_spoke_grade_eight_private_lower
      hG hNo14 hAlpha hLow hB hv hu hc hbv huv
    rw [hDegree] at hLower
    have hPrivEq : (oneContact G A (univ \ A)).card =
        (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
      have hPart (a : Fin 67) : (fiber G A (univ \ A) a).card = L a + U a := by
        have hEq : fiber G A (univ \ A) a =
            fiber G A (lows H \ A) a ∪ fiber G A (H \ A) a := by
          ext x
          simp only [fiber, lows, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
          tauto
        have hDisj : Disjoint (fiber G A (lows H \ A) a) (fiber G A (H \ A) a) := by
          apply Finset.disjoint_left.mpr
          intro x hx hy
          exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
            (mem_sdiff.mp (mem_filter.mp hy).1).1
        rw [hEq, card_union_of_disjoint hDisj]
      rw [← sum_fiber_sizes G A (univ \ A)]
      calc
        (∑ a ∈ A, (fiber G A (univ \ A) a).card) =
            ∑ a ∈ A, (L a + U a) := sum_congr rfl (fun a _ => hPart a)
        _ = (∑ a ∈ A, L a) + ∑ a ∈ A, U a := sum_add_distrib
    rw [hPrivEq] at hLower
    omega
  have hSlots := thirteen_ten_seven_spoke_grade_eight_high_slots
    hG hNo14 hAlpha hLow hB hv hu hc hbv huv
  have hSlots' : (∀ a ∈ A, L a ≤ 2) ∧
      (∀ a ∈ A, L a = 2 → U a = 0) ∧
      (∀ a ∈ A, L a = 1 → U a ≤ 2) ∧
      (∀ a ∈ A, L a = 0 → U a ≤ 5) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha; simpa [A, L] using hSlots.1 a (by simpa [A] using ha)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.1 a (by simpa [A] using ha) (by simpa [L] using hLa)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.2.1 a (by simpa [A] using ha) (by simpa [L] using hLa)
    · intro a ha hLa
      simpa [A, L, U] using hSlots.2.2.2 a (by simpa [A] using ha) (by simpa [L] using hLa)
  have hUu : U u ≤ 2 := by
    simpa [U, A] using thirteen_ten_grade_eight_mate_high_private_fiber_le_two
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv
  have hProfile := thirteen_ten_eleven_low_slot_profile A L U u hA8
    (mem_filter.mpr ⟨mem_univ u, huv⟩) hSlots'.1 hSlots'.2.1 hSlots'.2.2.1 hSlots'.2.2.2
    (by simpa [A, L] using hLowPriv) hPrivate hUu
  simpa [A, L, U, e] using hProfile

#print axioms thirteen_ten_grade_eight_eleven_low_slot_profile

open Classical in
theorem thirteen_ten_grade_eight_eleven_low_mate_high_neighbors_le_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card = 11) :
    (G.neighborFinset u ∩ H).card ≤ 3 := by
  classical
  let A := univ.filter (Bare G v)
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  let F := oneContact G A (H \ A)
  let W := (H.erase u).erase v
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ u, huv⟩
  have hvA : v ∉ A := by intro h; exact (mem_filter.mp h).2.1.ne rfl
  have hbc : bareContacts G H v = 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hAH : A ∩ H = {u} := by
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext z
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    have hcard : (H.filter (Bare G v)).card = 1 := by simpa [bareContacts] using hbc
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have huMem : u ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hu, huv⟩
    rw [hw] at huMem
    have huw : u = w := mem_singleton.mp huMem
    rw [hw, ← huw]
  have hUSumGe : 11 ≤ ∑ a ∈ A, U a := by
    have hMateD := thirteen_ten_grade_eight_mate_degree_eq_eleven
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
    have hLower := thirteen_ten_seven_spoke_grade_eight_private_lower
      hG hNo14 hAlpha hLow hB hv hu hc hbv huv
    rw [hMateD] at hLower
    have hPart (a : Fin 67) : (fiber G A (univ \ A) a).card = L a + U a := by
      have hEq : fiber G A (univ \ A) a =
          fiber G A (lows H \ A) a ∪ fiber G A (H \ A) a := by
        ext x
        simp only [fiber, lows, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
        tauto
      have hDisj : Disjoint (fiber G A (lows H \ A) a) (fiber G A (H \ A) a) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
          (mem_sdiff.mp (mem_filter.mp hy).1).1
      rw [hEq, card_union_of_disjoint hDisj]
    have hPrivEq : (oneContact G A (univ \ A)).card =
        (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
      rw [← sum_fiber_sizes G A (univ \ A)]
      calc
        (∑ a ∈ A, (fiber G A (univ \ A) a).card) =
            ∑ a ∈ A, (L a + U a) := sum_congr rfl (fun a _ => hPart a)
        _ = (∑ a ∈ A, L a) + ∑ a ∈ A, U a := sum_add_distrib
    have hLowEq : (∑ a ∈ A, L a) = 11 := by simpa [A, L] using hLowPriv
    rw [hPrivEq, hLowEq] at hLower
    omega
  have hFcard : F.card = ∑ a ∈ A, U a := by
    simpa [F, U] using (sum_fiber_sizes G A (H \ A)).symm
  have hFge : 11 ≤ F.card := by rw [hFcard]; exact hUSumGe
  have hVnotF : v ∉ F := by
    intro hvF
    have hvOne := (mem_filter.mp hvF).2
    have hAll : A.filter (G.Adj v) = A :=
      filter_eq_self.mpr (fun a ha => (mem_filter.mp ha).2.1)
    change (A.filter (G.Adj v)).card = 1 at hvOne
    rw [hAll, hA8] at hvOne
    omega
  have hHdiff : H \ A = H.erase u := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxH, hxA⟩ := mem_sdiff.mp hx
      apply mem_erase.mpr
      refine ⟨?_, hxH⟩
      intro hxu
      subst x
      exact hxA huA
    · intro hx
      obtain ⟨hxu, hxH⟩ := mem_erase.mp hx
      refine mem_sdiff.mpr ⟨hxH, ?_⟩
      intro hxA
      have hxAH : x ∈ A ∩ H := mem_inter.mpr ⟨hxA, hxH⟩
      rw [hAH] at hxAH
      exact hxu (mem_singleton.mp hxAH)
  have hvNeU : v ≠ u := by
    intro h
    subst v
    exact huv.1.ne rfl
  have hvEraseU : v ∈ H.erase u := mem_erase.mpr ⟨hvNeU, hv⟩
  have hWcard : W.card = 11 := by
    change ((H.erase u).erase v).card = 11
    rw [card_erase_of_mem hvEraseU, card_erase_of_mem hu, hH]
  have hFsub : F ⊆ W := by
    intro x hx
    have hxHA : x ∈ H \ A := (mem_filter.mp hx).1
    have hxEraseU : x ∈ H.erase u := by rw [← hHdiff]; exact hxHA
    have hxNeV : x ≠ v := by intro h; exact hVnotF (h ▸ hx)
    exact mem_erase.mpr ⟨hxNeV, hxEraseU⟩
  have hFeq : F = W := eq_of_subset_of_card_le hFsub (by rw [hWcard]; exact hFge)
  have hUu := thirteen_ten_grade_eight_mate_high_private_fiber_le_two
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv
  have hNsub : G.neighborFinset u ∩ H ⊆
      insert v (fiber G A (H \ A) u) := by
    intro x hx
    obtain ⟨hxN, hxH⟩ := mem_inter.mp hx
    have hAdj : G.Adj u x := (G.mem_neighborFinset u x).1 hxN
    have hxu : x ≠ u := by intro h; subst x; exact G.irrefl hAdj
    by_cases hxv : x = v
    · rw [hxv]
      exact mem_insert_self v _
    · have hxA : x ∉ A := by
        intro hxA
        have hxAH : x ∈ A ∩ H := mem_inter.mpr ⟨hxA, hxH⟩
        rw [hAH] at hxAH
        exact hxu (mem_singleton.mp hxAH)
      have hxW : x ∈ W := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxH⟩⟩
      have hxF : x ∈ F := hFeq.symm ▸ hxW
      have hContact : (A.filter (G.Adj x)).card = 1 := by
        simpa [F, oneContact, ordinaryContacts] using (mem_filter.mp hxF).2
      have huContact : u ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨huA, hAdj.symm⟩
      obtain ⟨a, ha⟩ := card_eq_one.mp hContact
      rw [ha] at huContact
      have hua : u = a := mem_singleton.mp huContact
      have hFilter : A.filter (G.Adj x) = {u} := by rw [ha, ← hua]
      have hxHA : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      have hxFiber : x ∈ fiber G A (H \ A) u := mem_filter.mpr ⟨hxHA, hFilter⟩
      exact mem_insert_of_mem hxFiber
  have hNcard : (G.neighborFinset u ∩ H).card ≤
      (insert v (fiber G A (H \ A) u)).card := card_le_card hNsub
  have hNcard' : (insert v (fiber G A (H \ A) u)).card ≤ 3 := by
    have := card_insert_le v (fiber G A (H \ A) u)
    have hUu' : (fiber G A (H \ A) u).card ≤ 2 := by simpa [A] using hUu
    omega
  exact hNcard.trans hNcard'

#print axioms thirteen_ten_grade_eight_eleven_low_mate_high_neighbors_le_three

open Classical in
theorem thirteen_ten_grade_eight_eleven_low_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card = 11) : False := by
  have hMateDegree := thirteen_ten_grade_eight_mate_degree_eq_eleven
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
  have hHighNeighbors := thirteen_ten_grade_eight_eleven_low_mate_high_neighbors_le_three
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu hLowPriv
  have hHighBare : bareContacts G H u ≤ 3 := by
    have hsub : H.filter (Bare G u) ⊆ G.neighborFinset u ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u x).2 (mem_filter.mp hx).2.1,
        (mem_filter.mp hx).1⟩
    simpa [bareContacts] using (card_le_card hsub).trans hHighNeighbors
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hcLower : 6 ≤ spokes G H u := by omega
  have hcUpper : spokes G H u ≤ 7 := ten_spokes_le_seven_of_thirteen_highs
    hG hNo14 hAlpha hLow hH hu
  have hcNeSeven : spokes G H u ≠ 7 := by
    intro hc7
    exact thirteen_ten_seven_spoke_grade_nine_impossible
      hG hNo14 hAlpha hLow hB hu hc7 hbu
  have hcSix : spokes G H u = 6 := by omega
  have hPure := thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hB hbu hcSix
  have hDegLe : G.degree u ≤ bareDegree G u := by
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, hPure x ((G.mem_neighborFinset u x).1 hx)⟩
  omega

#print axioms thirteen_ten_grade_eight_eleven_low_impossible

open Classical in
theorem thirteen_ten_grade_eight_twelve_low_mate_high_neighbors_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : 12 ≤ ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card) :
    (G.neighborFinset u ∩ H).card ≤ 2 := by
  classical
  let A := univ.filter (Bare G v)
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  let F := oneContact G A (H \ A)
  let W := (H.erase u).erase v
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ u, huv⟩
  have hvA : v ∉ A := by intro h; exact (mem_filter.mp h).2.1.ne rfl
  have hbc : bareContacts G H v = 1 := by
    have hsplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hAH : A ∩ H = {u} := by
    have hEq : A ∩ H = H.filter (Bare G v) := by
      ext z
      simp only [A, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [hEq]
    have hcard : (H.filter (Bare G v)).card = 1 := by simpa [bareContacts] using hbc
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have huMem : u ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hu, huv⟩
    rw [hw] at huMem
    have huw : u = w := mem_singleton.mp huMem
    rw [hw, ← huw]
  have hProfile := thirteen_ten_grade_eight_twelve_low_slot_profile
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu hLowPriv
  have hLowEq : (∑ a ∈ A, L a) = 12 := hProfile.1
  have hEmpty : (A.filter (fun a => L a = 0)).card = 2 := hProfile.2.1
  have hAllU : ∀ a ∈ A, U a = if L a = 0 then 5 else 0 := hProfile.2.2
  have hUu := thirteen_ten_grade_eight_mate_high_private_fiber_le_two
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv
  have hUuZero : U u = 0 := by
    by_cases hL0 : L u = 0
    · have hFive : U u = 5 := by simpa [hL0] using hAllU u huA
      have hUu' : U u ≤ 2 := by simpa [A] using hUu
      omega
    · simpa [hL0] using hAllU u huA
  have hUSum : (∑ a ∈ A, U a) = 10 := by
    calc
      (∑ a ∈ A, U a) = ∑ a ∈ A, (if L a = 0 then 5 else 0) :=
        sum_congr rfl (fun a ha => hAllU a ha)
      _ = ∑ a ∈ A.filter (fun a => L a = 0), (5 : ℕ) := by rw [← sum_filter]
      _ = 10 := by rw [sum_const, smul_eq_mul, hEmpty]
  have hFcard : F.card = ∑ a ∈ A, U a := by
    simpa [F, U] using (sum_fiber_sizes G A (H \ A)).symm
  have hVnotF : v ∉ F := by
    intro hvF
    have hvOne := (mem_filter.mp hvF).2
    have hAll : A.filter (G.Adj v) = A :=
      filter_eq_self.mpr (fun a ha => (mem_filter.mp ha).2.1)
    change (A.filter (G.Adj v)).card = 1 at hvOne
    rw [hAll, hA8] at hvOne
    omega
  have hHdiff : H \ A = H.erase u := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxH, hxA⟩ := mem_sdiff.mp hx
      apply mem_erase.mpr
      refine ⟨?_, hxH⟩
      intro hxu
      subst x
      exact hxA huA
    · intro hx
      obtain ⟨hxu, hxH⟩ := mem_erase.mp hx
      refine mem_sdiff.mpr ⟨hxH, ?_⟩
      intro hxA
      have hxAH : x ∈ A ∩ H := mem_inter.mpr ⟨hxA, hxH⟩
      rw [hAH] at hxAH
      exact hxu (mem_singleton.mp hxAH)
  have hvNeU : v ≠ u := by intro h; subst v; exact huv.1.ne rfl
  have hvEraseU : v ∈ H.erase u := mem_erase.mpr ⟨hvNeU, hv⟩
  have hWcard : W.card = 11 := by
    change ((H.erase u).erase v).card = 11
    rw [card_erase_of_mem hvEraseU, card_erase_of_mem hu, hH]
  have hFsub : F ⊆ W := by
    intro x hx
    have hxHA : x ∈ H \ A := (mem_filter.mp hx).1
    have hxEraseU : x ∈ H.erase u := by rw [← hHdiff]; exact hxHA
    have hxNeV : x ≠ v := by intro h; exact hVnotF (h ▸ hx)
    exact mem_erase.mpr ⟨hxNeV, hxEraseU⟩
  have hFinter : W ∩ F = F := by
    ext x
    simp only [mem_inter]
    constructor
    · intro hx
      exact hx.2
    · intro hxF
      exact ⟨hFsub hxF, hxF⟩
  have hMissing : (W \ F).card = 1 := by
    have hpart := card_sdiff_add_card_inter W F
    rw [hFinter, hWcard, hFcard, hUSum] at hpart
    omega
  have hUuZeroCard : (fiber G A (H \ A) u).card = 0 := by simpa [U] using hUuZero
  have hNsub : G.neighborFinset u ∩ H ⊆ insert v (W \ F) := by
    intro x hx
    obtain ⟨hxN, hxH⟩ := mem_inter.mp hx
    have hAdj : G.Adj u x := (G.mem_neighborFinset u x).1 hxN
    have hxu : x ≠ u := by intro h; subst x; exact G.irrefl hAdj
    by_cases hxv : x = v
    · rw [hxv]
      exact mem_insert_self v _
    · have hxA : x ∉ A := by
        intro hxA
        have hxAH : x ∈ A ∩ H := mem_inter.mpr ⟨hxA, hxH⟩
        rw [hAH] at hxAH
        exact hxu (mem_singleton.mp hxAH)
      have hxW : x ∈ W := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxH⟩⟩
      by_cases hxF : x ∈ F
      · have hContact : (A.filter (G.Adj x)).card = 1 := by
          simpa [F, oneContact, ordinaryContacts] using (mem_filter.mp hxF).2
        have huContact : u ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨huA, hAdj.symm⟩
        obtain ⟨a, ha⟩ := card_eq_one.mp hContact
        rw [ha] at huContact
        have hua : u = a := mem_singleton.mp huContact
        have hFilter : A.filter (G.Adj x) = {u} := by rw [ha, ← hua]
        have hxHA : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
        have hxFiber : x ∈ fiber G A (H \ A) u := mem_filter.mpr ⟨hxHA, hFilter⟩
        have : x ∈ fiber G A (H \ A) u := hxFiber
        have hCardPos : 0 < (fiber G A (H \ A) u).card := card_pos.mpr ⟨x, hxFiber⟩
        rw [hUuZeroCard] at hCardPos
        omega
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxW, hxF⟩)
  have hNcard := card_le_card hNsub
  have hInsert : (insert v (W \ F)).card ≤ 2 := by
    have := card_insert_le v (W \ F)
    rw [hMissing] at this
    omega
  exact hNcard.trans hInsert

#print axioms thirteen_ten_grade_eight_twelve_low_mate_high_neighbors_le_two

open Classical in
theorem thirteen_ten_grade_eight_twelve_low_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : 12 ≤ ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card) : False := by
  have hHighNeighbors := thirteen_ten_grade_eight_twelve_low_mate_high_neighbors_le_two
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu hLowPriv
  have hHighBare : bareContacts G H u ≤ 2 := by
    have hsub : H.filter (Bare G u) ⊆ G.neighborFinset u ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u x).2 (mem_filter.mp hx).2.1,
        (mem_filter.mp hx).1⟩
    simpa [bareContacts] using (card_le_card hsub).trans hHighNeighbors
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hcLower : 7 ≤ spokes G H u := by omega
  have hcUpper : spokes G H u ≤ 7 := ten_spokes_le_seven_of_thirteen_highs
    hG hNo14 hAlpha hLow hH hu
  have hcSeven : spokes G H u = 7 := by omega
  exact thirteen_ten_seven_spoke_grade_nine_impossible
    hG hNo14 hAlpha hLow hB hu hcSeven hbu

#print axioms thirteen_ten_grade_eight_twelve_low_impossible

open Classical in
theorem thirteen_ten_grade_eight_low_private_ge_eleven_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9)
    (hLowPriv : 11 ≤ ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card) : False := by
  by_cases hEq : ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card = 11
  · exact thirteen_ten_grade_eight_eleven_low_impossible
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu hEq
  · have h12 : 12 ≤ ∑ a ∈ univ.filter (Bare G v),
        (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card := by omega
    exact thirteen_ten_grade_eight_twelve_low_impossible
      hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu h12

#print axioms thirteen_ten_grade_eight_low_private_ge_eleven_impossible

open Classical in
theorem thirteen_ten_grade_eight_low_private_count_ge_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9) :
    11 ≤ ∑ a ∈ univ.filter (Bare G v),
      (fiber G (univ.filter (Bare G v)) (lows H \ univ.filter (Bare G v)) a).card := by
  classical
  let A := univ.filter (Bare G v)
  let L : Fin 67 → ℕ := fun a => (fiber G A (lows H \ A) a).card
  let U : Fin 67 → ℕ := fun a => (fiber G A (H \ A) a).card
  let F := oneContact G A (H \ A)
  let W := (H \ A).erase v
  have hA8 : A.card = 8 := by simpa [A, bareDegree] using hbv
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ u, huv⟩
  have hvA : v ∉ A := by intro h; exact (mem_filter.mp h).2.1.ne rfl
  have hvNeU : v ≠ u := by intro h; subst v; exact huv.1.ne rfl
  have hMateDegree := thirteen_ten_grade_eight_mate_degree_eq_eleven
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
  have hLower := thirteen_ten_seven_spoke_grade_eight_private_lower
    hG hNo14 hAlpha hLow hB hv hu hc hbv huv
  rw [hMateDegree] at hLower
  have hPart (a : Fin 67) : (fiber G A (univ \ A) a).card = L a + U a := by
    have hEq : fiber G A (univ \ A) a =
        fiber G A (lows H \ A) a ∪ fiber G A (H \ A) a := by
      ext x
      simp only [fiber, lows, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
      tauto
    have hDisj : Disjoint (fiber G A (lows H \ A) a) (fiber G A (H \ A) a) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
        (mem_sdiff.mp (mem_filter.mp hy).1).1
    rw [hEq, card_union_of_disjoint hDisj]
  have hPrivEq : (oneContact G A (univ \ A)).card =
      (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
    rw [← sum_fiber_sizes G A (univ \ A)]
    calc
      (∑ a ∈ A, (fiber G A (univ \ A) a).card) =
          ∑ a ∈ A, (L a + U a) := sum_congr rfl (fun a _ => hPart a)
      _ = (∑ a ∈ A, L a) + ∑ a ∈ A, U a := sum_add_distrib
  have hLowTotal : 22 ≤ (∑ a ∈ A, L a) + ∑ a ∈ A, U a := by
    rw [hPrivEq] at hLower
    omega
  have hVnotF : v ∉ F := by
    intro hvF
    have hvOne := (mem_filter.mp hvF).2
    have hAll : A.filter (G.Adj v) = A :=
      filter_eq_self.mpr (fun a ha => (mem_filter.mp ha).2.1)
    change (A.filter (G.Adj v)).card = 1 at hvOne
    rw [hAll, hA8] at hvOne
    omega
  have hWcard : W.card ≤ 11 := by
    have hSub : W ⊆ (H.erase u).erase v := by
      intro x hx
      have hxHA : x ∈ H \ A := mem_of_mem_erase hx
      have hxH : x ∈ H := (mem_sdiff.mp hxHA).1
      have hxNotA : x ∉ A := (mem_sdiff.mp hxHA).2
      have hxNeU : x ≠ u := by intro h; subst x; exact hxNotA huA
      have hxNeV : x ≠ v := (mem_erase.mp hx).1
      exact mem_erase.mpr ⟨hxNeV, mem_erase.mpr ⟨hxNeU, hxH⟩⟩
    have hvEraseU : v ∈ H.erase u := mem_erase.mpr ⟨hvNeU, hv⟩
    have hCap : ((H.erase u).erase v).card = 11 := by
      rw [card_erase_of_mem hvEraseU, card_erase_of_mem hu, hH]
    exact (card_le_card hSub).trans_eq hCap
  have hFsub : F ⊆ W := by
    intro x hx
    have hxHA : x ∈ H \ A := (mem_filter.mp hx).1
    have hxNeV : x ≠ v := by intro h; exact hVnotF (h ▸ hx)
    exact mem_erase.mpr ⟨hxNeV, hxHA⟩
  have hFcard : F.card = ∑ a ∈ A, U a := by
    simpa [F, U] using (sum_fiber_sizes G A (H \ A)).symm
  have hUSumLe : (∑ a ∈ A, U a) ≤ 11 := by
    rw [← hFcard]
    exact (card_le_card hFsub).trans hWcard
  have hLowLe : 11 ≤ ∑ a ∈ A, L a := by omega
  simpa [A, L] using hLowLe

#print axioms thirteen_ten_grade_eight_low_private_count_ge_eleven

open Classical in
theorem thirteen_ten_grade_eight_mate_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H)
    (hc : spokes G H v = 7) (hbv : bareDegree G v = 8) (huv : Bare G v u)
    (hbu : bareDegree G u = 9) : False := by
  have hLowPriv := thirteen_ten_grade_eight_low_private_count_ge_eleven
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu
  exact thirteen_ten_grade_eight_low_private_ge_eleven_impossible
    hG hNo14 hAlpha hLow hB hH hv hu hc hbv huv hbu hLowPriv

#print axioms thirteen_ten_grade_eight_mate_impossible

end

end Erdos151.Order67.ElevenHighThirteen
