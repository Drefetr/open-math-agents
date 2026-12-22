import Order67ThirteenHighNineGradeSevenSpokesFiveNoEnlargement
import Order67TwelveHighNineGradeSevenSmall
import Order67TenHighNineLowDegree

/-!
# The `t = 5` grade-seven case at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, lines 3302-3322, the last slice of
the grade-seven argument.

This module closes `spokes G H u ≤ 1` at a grade-seven hub `u` of thirteen
highs, assuming the uniform bound `spokes G H v ≤ 2` at every grade-seven high.
The proof mirrors `twelve_nine_grade_seven_spokes_le_two` from the twelve-high
case:

* an independent nine-set retaining five bare neighbours of an omitted hub has
  high width at least eight and at most five bare contacts at that hub;
* any eight-set of `G - u` retaining six of the seven bare neighbours would
  enlarge to such a nine-set, so the bare neighbourhood dominates `G - u` with
  clique low private fibres;
* the incidence bound then reads `118 ≤ 84 + 14 + 13`, a contradiction.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem thirteen_selected_bare_high_neighbors_omitted {I : Finset (Fin 67)} {v : Fin 67}
    (hI : G.IsIndepSet I) (hv : v ∈ I) : H.filter (Bare G v) ⊆ H \ I := by
  intro w hw
  obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
  exact mem_sdiff.mpr ⟨hwH, fun h => hI hv h hvw.1.ne hvw.1⟩

open Classical in
/-- At thirteen highs, an independent nine-set that retains five bare neighbours
of an omitted hub has high width at least eight and at most five bare contacts at
that hub, provided every grade-seven high has at most two low bare spokes. -/
theorem thirteen_nine_retained_five_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 2)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H) (huI : u ∉ I)
    (hKeep : 5 ≤ bareContacts G I u) :
    8 ≤ (I ∩ H).card ∧ bareContacts G I u ≤ 5 := by
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  let W := H \ I
  obtain ⟨hRaw, hMark⟩ := thirteen_nine_grade_seven_budgets hG hNo14 hH hAlpha hLowGrade
    hSpokes hGrade (d := 4) (fun v hv hv7 => by have := hSeven v hv hv7; omega) hI hI9
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card at hRaw
  change 52 + S.card + 4 * T.card ≤ 71 at hMark
  have hS9 : S.card ≤ 9 := (card_le_card inter_subset_left).trans_eq hI9
  have hRoot := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hTpos : 0 < T.card := by omega
  obtain ⟨v, hv⟩ := card_pos.mp hTpos
  have hSend (x : Fin 67) (hx : x ∈ T) : 5 ≤ bareContacts G H x := by
    obtain ⟨hxS, hx7⟩ := mem_filter.mp hx
    have hSpoke := hSeven x (mem_inter.mp hxS).2 hx7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    omega
  have hOmitted (x : Fin 67) (hx : x ∈ T) : H.filter (Bare G x) ⊆ W :=
    thirteen_selected_bare_high_neighbors_omitted hI (mem_inter.mp (mem_filter.mp hx).1).1
  have hWMin : 5 ≤ W.card := (hSend v hv).trans (card_le_card (hOmitted v hv))
  have hWhigh : W.card + S.card = 13 := by
    change (H \ I).card + (I ∩ H).card = 13
    rw [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hS8 : S.card ≤ 8 := by omega
  have hTen : 10 ≤ S.card + T.card := by omega
  have hTlow : T.card ≤ 3 := by omega
  have hThigh : 2 ≤ T.card := by omega
  have hExcess : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 3 := by omega
  have hRootThree : 3 ≤ bareContacts G I u - 2 := by omega
  have hContact : bareContacts G I u ≤ 5 := by omega
  have hCases : T.card = 2 ∨ T.card = 3 := by omega
  rcases hCases with hTtwo | hTthree
  · have hSeight : 8 ≤ S.card := by omega
    exact ⟨by simpa [S] using hSeight, hContact⟩
  · exfalso
    have hSseven : S.card = 7 := by omega
    have hWsix : W.card = 6 := by omega
    have huW : u ∈ W := mem_sdiff.mpr ⟨hu, huI⟩
    have hExact : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 3 := by omega
    have hEraseZero : (∑ z ∈ (univ \ I).erase u, (bareContacts G I z - 2)) = 0 := by
      have hsplit := sum_erase_add (univ \ I) (fun z => bareContacts G I z - 2)
        (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
      omega
    have hOther (z : Fin 67) (hz : z ∈ (univ \ I).erase u) : bareContacts G I z ≤ 2 := by
      have hzle : bareContacts G I z - 2 ≤
          ∑ x ∈ (univ \ I).erase u, (bareContacts G I x - 2) :=
        single_le_sum (s := (univ \ I).erase u)
          (f := fun x => bareContacts G I x - 2) (fun _ _ => Nat.zero_le _) hz
      omega
    have hWESub (w : Fin 67) (hw : w ∈ W.erase u) : w ∈ (univ \ I).erase u := by
      obtain ⟨hwu, hwW⟩ := mem_erase.mp hw
      have hwW' : w ∈ H \ I := by simpa [W] using hwW
      obtain ⟨hwH, hwI⟩ := mem_sdiff.mp hwW'
      exact mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨mem_univ w, hwI⟩⟩
    have hUpper : (∑ w ∈ W.erase u, bareContacts G T w) ≤ 10 := by
      have hEach : ∀ w ∈ W.erase u, bareContacts G T w ≤ 2 := by
        intro w hw
        have hTI : T ⊆ I := fun x hx => (mem_inter.mp (mem_filter.mp hx).1).1
        have hle : bareContacts G T w ≤ bareContacts G I w :=
          card_le_card (filter_subset_filter (Bare G w) hTI)
        have := hOther w (hWESub w hw)
        omega
      calc
        (∑ w ∈ W.erase u, bareContacts G T w) ≤ ∑ _w ∈ W.erase u, (2 : ℕ) :=
          sum_le_sum hEach
        _ = 2 * (W.erase u).card := by
          rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ = 10 := by
          rw [card_erase_of_mem huW, hWsix]
    have hFour (x : Fin 67) (hx : x ∈ T) : 4 ≤ bareContacts G (W.erase u) x := by
      have hsub := hOmitted x hx
      have hsub2 : H.filter (Bare G x) ⊆ insert u ((W.erase u).filter (Bare G x)) := by
        intro z hz
        obtain ⟨hzH, hzb⟩ := mem_filter.mp hz
        have hzW := hsub hz
        by_cases hzu : z = u
        · exact mem_insert.mpr (Or.inl hzu)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hzu, hzW⟩, hzb⟩))
      have hcard := card_le_card hsub2
      have huNot : u ∉ (W.erase u).filter (Bare G x) :=
        fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      rw [card_insert_of_notMem huNot] at hcard
      have hfive := hSend x hx
      change 5 ≤ (H.filter (Bare G x)).card at hfive
      change 4 ≤ ((W.erase u).filter (Bare G x)).card
      omega
    have hLower : 12 ≤ ∑ w ∈ W.erase u, bareContacts G T w := by
      have hTsum : 12 ≤ ∑ x ∈ T, bareContacts G (W.erase u) x := by
        have hsum := sum_le_sum (s := T) hFour
        rw [sum_const, smul_eq_mul, hTthree] at hsum
        omega
      have hComm : (∑ x ∈ T, bareContacts G (W.erase u) x) =
          ∑ w ∈ W.erase u, bareContacts G T w :=
        (sum_bareContacts_comm (W.erase u) T).symm
      omega
    omega

open Classical in
/-- At thirteen highs and ordinary independence nine, a grade-seven high with a
uniform two-spoke bound has at most one low bare spoke. -/
theorem thirteen_nine_grade_seven_spokes_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 2)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) :
    spokes G H u ≤ 1 := by
  by_contra! hBig
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  let K := (univ : Finset (Fin 67)) \ {u}
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hA7 : A.card = 7 := hu7
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hAK : A ⊆ K := fun v hv => mem_sdiff.mpr ⟨mem_univ _,
    fun h => huA ((mem_singleton.mp h) ▸ hv)⟩
  have hAWidth : (A ∩ H).card ≤ 5 := by
    have hWidth := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) u
    change (A ∩ H).card + spokes G H u = bareDegree G u at hWidth
    omega
  have hKeep (J : Finset (Fin 67)) : 7 - (A \ J).card ≤ bareContacts G J u := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
    have hCnt : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have hReject {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
      (hJK : J ⊆ K) (hLost : (A \ J).card ≤ 1)
      (hNear : A ⊆ J ∨ (J ∩ H).card ≤ 5) : False := by
    have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJK h)).2 (mem_singleton_self _)
    have hRetain : 5 ≤ bareContacts G J u := by have := hKeep J; omega
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ
      (eight_not_ordinary_local_of_five_bare_contacts hG hDegree hJ hJ8 huJ hRetain)
    have hI9 : I.card = 9 := by rw [hStep.size, hJ8]
    have hChain : EnlargementChain A I 2 :=
      .step (by omega) hLost (.step hStep.size hStep.lost (.refl I))
    obtain ⟨huI, _⟩ := retained_center_contact hOld hI hChain (by omega)
    have hProfile := thirteen_nine_retained_five_profile hG hNo14 hH hAlpha hLowGrade
      hSpokes hGrade hSeven hI hI9 hu huI (by omega)
    rcases hNear with hFull | hSmall
    · have hSubAI : A \ I ⊆ J \ I := by
        intro x hx
        obtain ⟨hxA, hxI⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hFull hxA, hxI⟩
      have hLostA : (A \ I).card ≤ 1 := (card_le_card hSubAI).trans hStep.lost
      have := hKeep I
      omega
    · have := step_high_bound (H := H) hStep
      omega
  have hDom (v : Fin 67) (hv : v ∈ K \ A) : 0 < ordinaryContacts G A v := by
    by_contra! hZero
    obtain ⟨hvK, hvA⟩ := mem_sdiff.mp hv
    let J := insert v A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA (fun x hx hvx => by
      have hPos : 0 < ordinaryContacts G A v :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
      omega)
    have hJ8 : J.card = 8 := by simp [J, hvA, hA7]
    have hAJ : A ⊆ J := subset_insert _ _
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr hAJ
    exact hReject hJ hJ8 (insert_subset hvK hAK) (by simp [hLost]) (Or.inl hAJ)
  let P := oneContact G A (K \ A)
  let L := (K \ A) \ H
  have hLFib (a : Fin 67) (ha : a ∈ A) : G.IsClique (fiber G A L a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    obtain ⟨hxO, hxH⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    obtain ⟨hyO, hyH⟩ := mem_sdiff.mp (mem_filter.mp hy).1
    obtain ⟨hxK, hxA⟩ := mem_sdiff.mp hxO
    obtain ⟨hyK, hyA⟩ := mem_sdiff.mp hyO
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hCard⟩ := swap_two hA ha (fiber_private hx hxA) (fiber_private hy hyA) hxy hMiss
    have hJ8 : J.card = 8 := hCard.trans (by omega)
    have hJK : J ⊆ K := insert_subset hxK (insert_subset hyK ((erase_subset _ _).trans hAK))
    have hLost : A \ J ⊆ {a} := by
      intro v hv
      apply mem_singleton.mpr
      by_contra hNe
      exact (mem_sdiff.mp hv).2 (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨hNe, (mem_sdiff.mp hv).1⟩)))
    have hLow : J ∩ H ⊆ A ∩ H := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with rfl | hvJ
      · exact (hxH hvH).elim
      · rcases mem_insert.mp hvJ with rfl | hvJ
        · exact (hyH hvH).elim
        · exact mem_inter.mpr ⟨mem_of_mem_erase hvJ, hvH⟩
    exact hReject (J := J) hJ hJ8 hJK (by simpa using card_le_card hLost)
      (Or.inr ((card_le_card hLow).trans hAWidth))
  have hPrivLow : (oneContact G A L).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hA7] using sum_le_sum (s := A) (fun a ha => fiber_card_le_two hG (hLFib a ha))
  have hPEq : P \ H = oneContact G A L := by ext v; simp [P, L, oneContact]; tauto
  have hPrivHigh : (P ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  have hCut := card_sdiff_add_card_inter P H
  rw [hPEq] at hCut
  have hEach (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
    have hOut : 0 < ordinaryContacts G ({u} : Finset (Fin 67)) v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_singleton_self _, (hOld v hv).1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G ({u} : Finset (Fin 67)) v
    change ordinaryContacts G K v + ordinaryContacts G ({u} : Finset (Fin 67)) v = G.degree v at hSplit
    have := hDegree v
    omega
  have hTotal : (∑ v ∈ A, ordinaryContacts G K v) ≤ 84 := by
    simpa [hA7] using sum_le_sum (s := A) hEach
  have hInc := induced_incidence_bound hA hAK hDom
  change 2 * (K.card - A.card) ≤ (∑ v ∈ A, ordinaryContacts G K v) + P.card at hInc
  have hK66 : K.card = 66 := by simp [K, card_sdiff]
  omega

#print axioms thirteen_nine_retained_five_profile
#print axioms thirteen_nine_grade_seven_spokes_le_one

end Erdos151.Order67.ElevenHighThirteen
