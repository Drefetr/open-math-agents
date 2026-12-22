import Order67ManyHighNineOrdinary

/-! The ordinary degree cost excludes bare grade nine through fourteen highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem nine_low_extra_indep_size
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu4 : 4 ≤ spokes G H u) {T : Finset (Fin 67)}
    (hExtra : ∀ v ∈ T, G.Adj u v ∧ ¬ Bare G u v)
    (hTL : T ⊆ lows H) (hT : G.IsIndepSet T) : bareDegree G u + T.card ≤ 8 := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let I := B ∪ T
  have hDisj : Disjoint B T := disjoint_left.mpr fun v hvB hvT =>
    (hExtra v hvT).2 (mem_filter.mp hvB).2
  have hCard : I.card = bareDegree G u + T.card := card_union_of_disjoint hDisj
  have hI : G.IsIndepSet I := TenHighThirteen.bare_neighborhood_union_extra_independent hExtra hT
  have hMax := hI.card_le_indepNum
  by_contra! hLarge
  have hI9 : I.card = 9 := by omega
  have huI : u ∉ I := fun hu =>
    (mem_union.mp hu).elim (fun h => G.irrefl (mem_filter.mp h).2.1)
      (fun h => G.irrefl (hExtra u h).1)
  have hWidth : I ∩ H ⊆ B ∩ H := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_union.mp hvI).resolve_right
      (fun hvT => (mem_sdiff.mp (hTL hvT)).2 hvH), hvH⟩
  have hOld : bareDegree G u ≤ bareContacts G I u :=
    card_le_card (show B ⊆ I.filter (Bare G u) from
      fun v hv => mem_filter.mpr ⟨mem_union_left _ hv, (mem_filter.mp hv).2⟩)
  have hCap := nine_retained_bare_contacts_le_high_width_add_three hG hNo14 hAlpha
    hLowGrade hI hI9 huI
  have hPart := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) u
  change (B ∩ H).card + spokes G H u = bareDegree G u at hPart
  have hLe := card_le_card hWidth
  omega

open Classical in
private theorem nine_ordinary_low_degree_at_bare_high_neighbor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u v : Fin 67} (hu : u ∈ H) (huv : Bare G u v)
    (hSpoke : spokes G H v ≤ 6) :
    ordinaryContacts G (lows H) v + 2 * bareDegree G v ≤ 22 := by
  have hUpper := (bare_degree_le_independence_number G v).trans_eq hAlpha
  have hDegree : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  by_cases hSmall : bareDegree G v ≤ 5
  · have hContact : 0 < ordinaryContacts G H v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huv.1.symm⟩⟩
    have hSplit := ordinary_degree_high_low_partition G H v
    change ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v at hSplit
    omega
  have hPair := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) v
  change ordinaryContacts G (lows H) v + bareDegree G v ≤ spokes G H v + G.degree v at hPair
  let E := (lows H).filter fun x => G.Adj v x ∧ ¬ Bare G v x
  have hE (x : Fin 67) (hx : x ∈ E) : G.Adj v x ∧ ¬ Bare G v x := (mem_filter.mp hx).2
  have hPart : ordinaryContacts G (lows H) v = spokes G H v + E.card := by
    let A := (lows H).filter (G.Adj v)
    have hB : A.filter (Bare G v) = (lows H).filter (Bare G v) := by
      ext x
      simp only [A, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
    have hEeq : A.filter (fun x => ¬ Bare G v x) = E := by ext x; simp [A, E, and_assoc]
    have h := card_filter_add_card_filter_not (s := A) (Bare G v)
    rw [hB, hEeq] at h
    exact h.symm
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact hG _ (hTC.insert (a := v) fun x hx => (hE x (hTE hx)).1)
  have hLimit (hLarge : 4 ≤ spokes G H v) (T : Finset (Fin 67)) (hTE : T ⊆ E)
      (hT : G.IsIndepSet T) : bareDegree G v + T.card ≤ 8 :=
    nine_low_extra_indep_size hG hNo14 hAlpha hLowGrade hLarge
      (fun x hx => hE x (hTE hx)) (hTE.trans (filter_subset _ _)) hT
  have hCases : bareDegree G v = 6 ∨ bareDegree G v = 7 ∨
      bareDegree G v = 8 ∨ bareDegree G v = 9 := by omega
  rcases hCases with h6 | h7 | h8 | h9
  · by_cases hSmall : spokes G H v ≤ 3
    · omega
    have hCap := triangleFree_independentTwo_card_le_five hTri (fun T hTE hT => by
      have := hLimit (by omega) T hTE hT
      omega)
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hHigh : 0 < bareContacts G H v := card_pos.mpr
      ⟨u, mem_filter.mpr ⟨hu, ⟨huv.1.symm, fun ⟨x, hxv, hxu⟩ => huv.2 ⟨x, hxu, hxv⟩⟩⟩⟩
    omega
  · by_cases hSmall : spokes G H v ≤ 3
    · have := nine_degree_le_twelve_of_bare_seven hG hAlpha h7
      omega
    have hClique : G.IsClique (E : Set (Fin 67)) := by
      intro x hx y hy hxy
      by_contra hNot
      have hInd : G.IsIndepSet ({x, y} : Finset (Fin 67)) :=
        indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hNot)
      have hSub : ({x, y} : Finset (Fin 67)) ⊆ E :=
        insert_subset hx (singleton_subset_iff.mpr hy)
      have hBound := hLimit (by omega) _ hSub hInd
      rw [card_pair hxy] at hBound
      omega
    have hE2 : E.card ≤ 2 := by
      by_contra! hBig
      obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
      exact hTri (coe_subset.mpr hTE) ⟨hClique.subset (coe_subset.mpr hTE), hT3⟩
    omega
  · by_cases hSmall : spokes G H v ≤ 3
    · have := independence_nine_grade_eight_degree_le_ten hG hAlpha h8
      omega
    have hE0 : E.card = 0 := by
      by_contra hNot
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hNot)
      have hBound := hLimit (by omega) {x} (singleton_subset_iff.mpr hx) (by simp)
      simp only [card_singleton] at hBound
      omega
    omega
  · have hPure := independence_nine_grade_nine_pure hAlpha h9
    have hOrd := pure_vertex_degree_eq_bare_degree hPure
    let I := (univ : Finset (Fin 67)).filter (Bare G v)
    have hI : G.IsIndepSet I := bareNeighbors_independent G univ v
    have hvI : v ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
    have hRetain : bareContacts G I v = 9 := by
      change (I.filter (Bare G v)).card = 9
      rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)]
      exact h9
    have hWidth := nine_retained_bare_contacts_le_high_width_add_three hG hNo14 hAlpha
      hLowGrade hI h9 hvI
    have hPart := TenHighThirteen.nine_bare_neighborhood_width (G := G) (H := H) v
    change (I ∩ H).card + spokes G H v = bareDegree G v at hPart
    omega

open Classical in
/-- No grade-nine high remains at ordinary independence nine with up to fourteen
highs once their bare low degrees are capped at six. -/
theorem nine_bare_grade_le_eight_of_at_most_fourteen_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card ≤ 14) (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 8 := by
  by_contra! hBig
  have hu9 : bareDegree G u = 9 := by
    have := (bare_degree_le_independence_number G u).trans_eq hAlpha
    omega
  let I := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := I ∩ H
  have hI9 : I.card = 9 := hu9
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hEdge (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun h => G.irrefl (hEdge u h).1
  have hRetain : bareContacts G I u = 9 := by
    change (I.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hEdge, hI9]
  have hWidth := nine_retained_bare_contacts_le_high_width_add_three hG hNo14 hAlpha
    hLowGrade hI hI9 huI
  change bareContacts G I u ≤ S.card + 3 at hWidth
  have hOrd := sum_le_sum (s := S) (fun v hv =>
    nine_ordinary_low_degree_at_bare_high_neighbor hG hNo14 hAlpha hLowGrade hu
      (hEdge v (mem_inter.mp hv).1) (hSpoke v (mem_inter.mp hv).2))
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hOrd
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G I :=
    effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hContacts : (I \ H).card = ordinaryContacts G (I \ H) u := by
    change (I \ H).card = ((I \ H).filter (G.Adj u)).card
    rw [filter_eq_self.mpr (fun v hv => (hEdge v (mem_sdiff.mp hv).1).1)]
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hPrivate := ordinary_private_budget_of_local (P := ∅) hG hLocal (empty_subset _) (by simp)
  have hLower := ordinary_low_contacts_lower_bound hI hLocal.1 (fun v _ => hDegree v)
    hu huI hContacts.le hPrivate
  rw [hI9, card_empty] at hLower
  change 2 * 67 + 15 * S.card + 0 + (I \ H).card ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * 9 + 2 * H.card at hLower
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  omega

#print axioms nine_bare_grade_le_eight_of_at_most_fourteen_highs

end Erdos151.Order67.ElevenHighThirteen
