import Order67TwelveHighElevenSixGradeTenSmall
import Order67TwelveHighElevenSupportScreenCore

/-! Reduce the twelve-high independence-eleven branch with at most six low spokes to finite checks. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_complete {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨z, hzv, hzu⟩ => h.2 ⟨z, hzu, hzv⟩⟩

open Classical in
theorem Context.six_grade_nine_has_replacement_support (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67} (hp : p ∈ H)
    (hp9 : bareDegree G p = 9) (hp6 : spokes G H p = 6) :
    ∃ Y ⊆ H, G.IsIndepSet Y ∧ Y.card = 5 ∧ p ∉ Y ∧
      H.filter (Bare G p) ⊆ Y ∧ (∀ y ∈ Y, 5 ≤ spokes G H y) ∧
      11 + (Y.filter fun y => spokes G H y = 5).card ≤
        ∑ v ∈ H \ insert p Y, min 2 (bareContacts G Y v) := by
  let A := bareRow G p
  have hA9 : A.card = 9 := hp9
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ p
  have hpA : p ∉ A := fun h => G.irrefl (mem_filter.mp h).2.1
  have hAWidth : (A ∩ H).card = 3 := by
    have hPart := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hPart
    omega
  have hNotLocal : ¬ OrdinaryLocal G A := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hA hLoc hA9
    change 52 ≤ effective G A at hFloor
    have hBare : bareContacts G A p = 9 := by
      change (A.filter (Bare G p)).card = 9
      have hAA : A.filter (Bare G p) = A := by
        apply filter_eq_self.mpr
        intro x hx
        exact (mem_filter.mp hx).2
      rw [hAA, hA9]
    have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := A)
      (fun x hx => c.six_grade_le_nine hSpokes (mem_inter.mp hx).2)
    have hCenter := centered_excess hA hpA
    have hPart := card_sdiff_add_card_inter A H
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hA hNotLocal
  obtain ⟨hJ10, hJLocal, hpJ, hWidth, hRetainHigh, hRetainLow, hDef⟩ :=
    c.six_grade_nine_successor_width_five hSpokes hp hp9 hp6 hJ hStep
  let Y := J ∩ H
  have hYH : Y ⊆ H := inter_subset_right
  have hYJ : Y ⊆ J := inter_subset_left
  have hY5 : Y.card = 5 := hWidth
  have hpY : p ∉ Y := fun h => hpJ (hYJ h)
  have hOld : H.filter (Bare G p) ⊆ Y := by
    intro x hx
    obtain ⟨hxH, he⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hRetainHigh (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, hxH⟩), hxH⟩
  have hYLow (y : Fin 67) (hy : y ∈ Y) : 5 ≤ spokes G H y := by
    have hAt := single_le_sum (s := Y) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hy
    change 6 - spokes G H y ≤ sixDeficit G H J at hAt
    omega
  have hCount : (Y.filter fun y => spokes G H y = 5).card = sixDeficit G H J := by
    calc
      _ = ∑ y ∈ Y.filter (fun y => spokes G H y = 5), (1 : Nat) := by simp
      _ = ∑ y ∈ Y, (if spokes G H y = 5 then 1 else 0) := by rw [sum_filter]
      _ = _ := sum_congr rfl fun y hy => by
        have := hYLow y hy
        have := hSpokes y (hYH hy)
        split <;> omega
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hJLocal hJ10
  change 63 ≤ effective G J at hFloor
  have hMark := c.six_marked_budget_with_shortages hSpokes hJ (mem_sdiff.mpr ⟨hp, hpJ⟩)
  let O := H \ insert p Y
  have hO : O = (H \ J).erase p := by ext x; simp [O, Y] <;> tauto
  have hO6 : O.card = 6 := by
    have hPart := card_sdiff_add_card_eq_card (insert_subset hp hYH)
    change O.card + (insert p Y).card = H.card at hPart
    rw [card_insert_of_notMem hpY, hY5, c.twelve] at hPart
    omega
  have hShort : (∑ v ∈ O, (2 - bareContacts G Y v)) = markedShortage G H J p := by
    rw [hO]
    rfl
  have hSaturate : (∑ v ∈ O, min 2 (bareContacts G Y v)) +
      (∑ v ∈ O, (2 - bareContacts G Y v)) = 12 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ O, (2 : Nat) := sum_congr rfl fun _ _ => by omega
      _ = _ := by simp [hO6]
  refine ⟨Y, hYH, hJ.mono (coe_subset.mpr hYJ), hY5, hpY, hOld, hYLow, ?_⟩
  change 11 + (Y.filter fun y => spokes G H y = 5).card ≤ ∑ v ∈ O, min 2 (bareContacts G Y v)
  omega

open Classical in
private noncomputable def bareHighGraph (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) :
    SimpleGraph H where
  Adj x y := Bare G x.val y.val
  symm := ⟨fun _ _ h => bare_symm_complete h⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private noncomputable def onHighs (H S : Finset (Fin 67)) : Finset H := by
  classical
  exact univ.filter fun v => v.val ∈ S

open Classical in
@[simp] private theorem mem_onHighs {S : Finset (Fin 67)} {v : H} :
    v ∈ onHighs H S ↔ v.val ∈ S := by simp [onHighs]

private abbrev forgetHigh (H : Finset (Fin 67)) : H ↪ Fin 67 :=
  Function.Embedding.subtype (· ∈ H)

open Classical in
private theorem map_onHighs {S : Finset (Fin 67)} (hS : S ⊆ H) :
    (onHighs H S).map (forgetHigh H) = S := by
  ext v
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    exact mem_onHighs.mp hx
  · intro h
    exact mem_map.mpr ⟨⟨v, hS h⟩, mem_onHighs.mpr h, rfl⟩

open Classical in
private theorem card_onHighs {S : Finset (Fin 67)} (hS : S ⊆ H) :
    (onHighs H S).card = S.card := by
  calc
    _ = ((onHighs H S).map (forgetHigh H)).card := by rw [card_map]
    _ = S.card := congrArg card (map_onHighs hS)

open Classical in
private theorem degree_bareHigh (v : H) :
    (bareHighGraph G H).degree v = bareContacts G H v.val := by
  have hEq : (bareHighGraph G H).neighborFinset v = onHighs H (H.filter (Bare G v.val)) := by
    ext x
    rw [mem_neighborFinset, mem_onHighs]
    exact ⟨fun h => mem_filter.mpr ⟨x.property, h⟩, fun h => (mem_filter.mp h).2⟩
  rw [← (bareHighGraph G H).card_neighborFinset_eq_degree, hEq,
    card_onHighs (filter_subset _ _)] <;> rfl

open Classical in
private theorem label_support_cut {X : Finset (Fin 67)} (hX : X ⊆ H)
    (hX5 : X.card = 5) (hW7 : (H \ X).card = 7) :
    ∃ (e : SupportScreen.Vertex ≃ H), (∀ i : Fin 5, (e (.inl i)).val ∈ X) ∧
      (∀ j : Fin 7, (e (.inr j)).val ∈ H \ X) ∧
      (univ.map (show Fin 7 ↪ Fin 67 from ⟨fun j => (e (.inr j)).val,
        fun i j h => Sum.inr.inj (e.injective (Subtype.ext h))⟩)) = H \ X := by
  let W := H \ X
  let f : Fin 5 ≃ X := (Fintype.equivFinOfCardEq (by simpa using hX5)).symm
  let g : Fin 7 ≃ W := (Finset.equivFinOfCardEq hW7).symm
  let L (i : Fin 5) : H := ⟨(f i).val, hX (f i).property⟩
  let R (j : Fin 7) : H := ⟨(g j).val, (mem_sdiff.mp (g j).property).1⟩
  let map := Sum.elim L R
  have hInj : Function.Injective map := by
    intro u v h
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg Sum.inl (f.injective (Subtype.ext (congrArg (fun z : H => z.val) h)))
    · exact ((mem_sdiff.mp (g v).property).2 ((congrArg Subtype.val h) ▸ (f u).property)).elim
    · exact ((mem_sdiff.mp (g u).property).2 ((congrArg Subtype.val h).symm ▸ (f v).property)).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext (congrArg (fun z : H => z.val) h)))
  have hSurj : Function.Surjective map := by
    intro v
    by_cases hv : v.val ∈ X
    · obtain ⟨i, hi⟩ := f.surjective ⟨v.val, hv⟩
      exact ⟨.inl i, Subtype.ext (congrArg (fun z : X => z.val) hi)⟩
    · obtain ⟨j, hj⟩ := g.surjective ⟨v.val, mem_sdiff.mpr ⟨v.property, hv⟩⟩
      exact ⟨.inr j, Subtype.ext (congrArg (fun z : W => z.val) hj)⟩
  let e := Equiv.ofBijective map ⟨hInj, hSurj⟩
  refine ⟨e, fun i => (f i).property, fun j => (g j).property, ?_⟩
  ext v
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    exact (g j).property
  · intro h
    obtain ⟨j, hj⟩ := g.surjective ⟨v, h⟩
    exact mem_map.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩

open Classical in
theorem Context.six_spokes_impossible_of_checks (c : Context G H)
    (hCrossing : ∀ small r, SupportScreen.checkCrossingChunk small r = true)
    (hReplay : ∀ r j, SupportScreen.checkCompletionChunk r j = true)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) : False := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let X := I ∩ H
  let W := H \ X
  obtain ⟨hX5, hX6, hCover, hRaw⟩ := c.six_maximum_support hSpokes hI.isIndepSet (hI.card_eq.trans c.eleven)
  have hXH : X ⊆ H := inter_subset_right
  have hWX : W = H \ I := by ext x; simp [W, X] <;> tauto
  have hW7 : W.card = 7 := by
    rw [hWX]
    have hCount := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hX5] at hCount
    omega
  have hXRaw : (∑ x ∈ X, (9 - bareDegree G x)) ≤ 1 := by
    have hEq : (∑ x ∈ X, (9 - bareDegree G x)) + (∑ x ∈ X, bareDegree G x) = 45 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ X, (9 : Nat) := sum_congr rfl fun x hx =>
          Nat.sub_add_cancel (c.six_grade_le_nine hSpokes (hXH hx))
        _ = _ := by simp [show X.card = 5 from hX5]
    change (∑ x ∈ X, bareDegree G x) ≥ 44 at hRaw
    omega
  have hXBounds (x : Fin 67) (hx : x ∈ X) :
      bareDegree G x = 8 ∨ bareDegree G x = 9 := by
    have hHere := single_le_sum (s := X) (f := fun v => 9 - bareDegree G v) (fun _ _ => Nat.zero_le _) hx
    have hLe := c.six_grade_le_nine hSpokes (hXH hx)
    omega
  have hUnique (x y : Fin 67) (hx : x ∈ X) (hy : y ∈ X)
      (hx8 : bareDegree G x = 8) (hy8 : bareDegree G y = 8) : x = y := by
    by_contra hNe
    have hSub : ({x,y} : Finset (Fin 67)) ⊆ X := by simp [insert_subset_iff, hx, hy]
    have hBound := sum_le_sum_of_subset_of_nonneg (f := fun v => 9 - bareDegree G v)
      hSub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hNe : x ∉ ({y} : Finset (Fin 67))), sum_singleton] at hBound
    omega
  have hXWidth (x : Fin 67) (hx : x ∈ X) :
      bareContacts G W x = 2 ∨ bareContacts G W x = 3 := by
    have hEq : W.filter (Bare G x) = H.filter (Bare G x) := by
      ext y
      simp only [W, mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, fun hy => hI.isIndepSet (mem_inter.mp hx).1 (mem_inter.mp hy).1 h.2.1.ne h.2.1⟩, h.2⟩⟩
    have hCross : bareContacts G W x = bareContacts G H x := congrArg card hEq
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hSpoke := hX6 x hx
    have hBare := hXBounds x hx
    omega
  have hWMin (w : Fin 67) (hw : w ∈ W) : 2 ≤ bareContacts G X w := hCover w (hWX ▸ hw)
  have hWMax (w : Fin 67) (hw : w ∈ W) : bareContacts G X w ≤ 3 := by
    have hXS : (∑ x ∈ X, bareContacts G W x) ≤ 15 := by
      have hEach (x : Fin 67) (hx : x ∈ X) : bareContacts G W x ≤ 3 := by have := hXWidth x hx; omega
      simpa [show X.card = 5 from hX5] using sum_le_sum hEach
    rw [sum_bareContacts_comm X W] at hXS
    have hW6 : (W.erase w).card = 6 := by rw [card_erase_of_mem hw, hW7]
    have hRest : 12 ≤ ∑ v ∈ W.erase w, bareContacts G X v := by
      simpa [hW6] using (sum_le_sum (s := W.erase w) fun v hv => hWMin v (mem_of_mem_erase hv))
    have hPart := sum_erase_add W (bareContacts G X) hw
    omega
  have hFive (v : Fin 67) (hv : v ∈ H) : 5 ≤ spokes G H v := by
    by_cases hvX : v ∈ X
    · have := hX6 v hvX
      omega
    · let N := X.filter (Bare G v)
      have hN2 : 2 ≤ N.card := hWMin v (mem_sdiff.mpr ⟨hv, hvX⟩)
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < N.card by omega)
      have hA (x : Fin 67) (hx : x ∈ N) (hx9 : bareDegree G x = 9) :
          5 ≤ spokes G H v := by
        obtain ⟨hxX, hEdge⟩ := mem_filter.mp hx
        obtain ⟨Y, _, _, _, _, hOld, hC, _⟩ :=
          c.six_grade_nine_has_replacement_support hSpokes (hXH hxX) hx9 (hX6 x hxX)
        exact hC v (hOld (mem_filter.mpr ⟨hv, bare_symm_complete hEdge⟩))
      by_cases ha9 : bareDegree G a = 9
      · exact hA a ha ha9
      · have ha8 := (hXBounds a (mem_filter.mp ha).1).resolve_right ha9
        have hb9 : bareDegree G b = 9 := (hXBounds b (mem_filter.mp hb).1).resolve_left
          (fun hb8 => hab (hUnique a b (mem_filter.mp ha).1 (mem_filter.mp hb).1 ha8 hb8))
        exact hA b hb hb9
  obtain ⟨e, hEL, hER, hMapW⟩ := label_support_cut hXH hX5 hW7
  let eL : Fin 5 ↪ Fin 67 := ⟨fun i => (e (.inl i)).val,
    fun i j h => Sum.inl.inj (e.injective (Subtype.ext h))⟩
  let eR : Fin 7 ↪ Fin 67 := ⟨fun i => (e (.inr i)).val,
    fun i j h => Sum.inr.inj (e.injective (Subtype.ext h))⟩
  have hMapX : univ.map eL = X := by
    ext v
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact hEL i
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, hXH hv⟩
      cases i with
      | inl i => exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
      | inr i =>
        have hV := hER i
        have he : (e (.inr i)).val = v := congrArg Subtype.val hi
        exact ((mem_sdiff.mp hV).2 (he.symm ▸ hv)).elim
  let B := bareHighGraph G H
  let M := onHighs H (H.filter fun v => spokes G H v = 5)
  have hCol (i : Fin 5) :
      (univ.filter fun w : Fin 7 => B.Adj (e (.inl i)) (e (.inr w))).card =
      bareContacts G W (e (.inl i)).val := by
    change (univ.filter fun w : Fin 7 => B.Adj (e (.inl i)) (e (.inr w))).card =
      (W.filter (Bare G (e (.inl i)).val)).card
    rw [show W = H \ X from rfl, ← hMapW, filter_map, card_map]
    rfl
  have hRow (w : Fin 7) :
      (univ.filter fun i : Fin 5 => B.Adj (e (.inl i)) (e (.inr w))).card =
      bareContacts G X (e (.inr w)).val := by
    unfold bareContacts
    rw [← hMapX, filter_map, card_map]
    apply congrArg card
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨bare_symm_complete, bare_symm_complete⟩
  have hColSmall (i : Fin 5) (hi : bareContacts G W (e (.inl i)).val = 2) :
      bareDegree G (e (.inl i)).val = 8 := by
    let x := (e (.inl i)).val
    have hx := hEL i
    have hEq : W.filter (Bare G x) = H.filter (Bare G x) := by
      ext y
      simp only [W, mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, fun hy => hI.isIndepSet (mem_inter.mp hx).1 (mem_inter.mp hy).1 h.2.1.ne h.2.1⟩, h.2⟩⟩
    have hCross : bareContacts G W x = bareContacts G H x := congrArg card hEq
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hSpoke := hX6 x hx
    change bareContacts G W x = 2 at hi
    change bareDegree G x = 8
    omega
  apply SupportScreen.support_screen_impossible_of_checks hCrossing hReplay B e M
  · intro i j h
    change Bare G (e (.inl i)).val (e (.inl j)).val at h
    exact hI.isIndepSet (mem_inter.mp (hEL i)).1 (mem_inter.mp (hEL j)).1 h.1.ne h.1
  · refine ⟨?_, ?_⟩
    · intro i
      simp only [hCol]
      exact hXWidth _ (hEL i)
    · intro i j hi hj
      simp only [hCol] at hi hj
      exact Sum.inl.inj (e.injective (Subtype.ext (hUnique _ _ (hEL i) (hEL j)
        (hColSmall i hi) (hColSmall j hj))))
  · intro w
    dsimp only
    rw [hRow]
    exact ⟨hWMin _ (hER w), hWMax _ (hER w)⟩
  · intro w z h i he
    change Bare G (e (.inr w)).val (e (.inr z)).val at h
    change Bare G (e (.inl i)).val (e (.inr w)).val ∧
      Bare G (e (.inl i)).val (e (.inr z)).val at he
    exact h.2 ⟨(e (.inl i)).val, he.1.1, he.2.1⟩
  · intro v
    change (bareHighGraph G H).degree v ≤ 4
    rw [degree_bareHigh]
    have hGrade := c.six_grade_le_nine hSpokes v.property
    have hC := hFive v.val v.property
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v.val
    omega
  · intro i h
    have hFive := (mem_filter.mp (mem_onHighs.mp h)).2
    have := hX6 (e (.inl i)).val (hEL i)
    omega
  · intro v hv
    change (bareHighGraph G H).degree v = 4 at hv
    rw [degree_bareHigh] at hv
    have hGrade := c.six_grade_le_nine hSpokes v.property
    have hC := hFive v.val v.property
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v.val
    exact mem_onHighs.mpr (mem_filter.mpr ⟨v.property, by omega⟩)
  · intro v hvM hv3
    change (bareHighGraph G H).degree v = 3 at hv3
    rw [degree_bareHigh] at hv3
    have hv6 : spokes G H v.val = 6 := by
      have hMin := hFive v.val v.property
      have hMax := hSpokes v.val v.property
      have hn : spokes G H v.val ≠ 5 := fun h =>
        hvM (mem_onHighs.mpr (mem_filter.mpr ⟨v.property, h⟩))
      omega
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v.val
    have hv9 : bareDegree G v.val = 9 := by omega
    obtain ⟨Y, hYH, hYInd, hY5, hvY, hOld, _, hScore⟩ :=
      c.six_grade_nine_has_replacement_support hSpokes v.property hv9 hv6
    let S := onHighs H Y
    have hS5 : S.card = 5 := (card_onHighs hYH).trans hY5
    have hSInd : B.IsIndepSet S := by
      intro a ha b hb hne hAdj
      change Bare G a.val b.val at hAdj
      exact hYInd (mem_onHighs.mp ha) (mem_onHighs.mp hb) hAdj.1.ne hAdj.1
    have hBase : B.neighborFinset v ⊆ S := by
      intro x hx
      have hvx : Bare G v.val x.val := (B.mem_neighborFinset v x).1 hx
      exact mem_onHighs.mpr (hOld (mem_filter.mpr ⟨x.property, hvx⟩))
    have hCap : SupportScreen.cappedOutside B v S =
        ∑ w ∈ H \ insert v.val Y, min 2 (bareContacts G Y w) := by
      let O := H \ insert v.val Y
      have hO : univ \ insert v S = onHighs H O := by
        ext w
        have hmem : (w ∈ insert v S) ↔ (w.val ∈ insert v.val Y) := by
          simp only [S, mem_insert, mem_onHighs]
          exact ⟨fun h => h.elim (fun h => Or.inl (congrArg Subtype.val h))
              (fun h => Or.inr h),
            fun h => h.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr h)⟩
        simp only [mem_sdiff, mem_univ, true_and, mem_onHighs, O, w.property]
        exact not_congr hmem
      have hContact (w : H) : (S.filter (B.Adj w)).card = bareContacts G Y w.val := by
        have hEq : S.filter (B.Adj w) = onHighs H (Y.filter (Bare G w.val)) := by
          ext x
          simp [S, B, bareHighGraph]
        rw [hEq, card_onHighs ((filter_subset _ _).trans hYH)]
        rfl
      unfold SupportScreen.cappedOutside
      rw [hO]
      change _ = ∑ w ∈ O, min 2 (bareContacts G Y w)
      calc
        _ = ∑ w ∈ (onHighs H O).map (forgetHigh H), min 2 (bareContacts G Y w) := by
          rw [sum_map]
          exact sum_congr rfl fun w _ => congrArg (min 2) (hContact w)
        _ = _ := by rw [map_onHighs (sdiff_subset : O ⊆ H)]
    have hMarks : (S ∩ M).card = (Y.filter fun y => spokes G H y = 5).card := by
      have hEq : S ∩ M = onHighs H (Y.filter fun y => spokes G H y = 5) := by
        ext x
        simp [S, M, x.property]
      rw [hEq, card_onHighs ((filter_subset _ _).trans hYH)]
    exact ⟨S, hSInd, hS5, fun h => hvY (mem_onHighs.mp h), hBase, by rw [hMarks, hCap]; exact hScore⟩

#print axioms Context.six_spokes_impossible_of_checks

end Erdos151.Order67.TwelveHighEleven
