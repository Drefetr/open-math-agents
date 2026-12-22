import Order67TenAnchorTightLinks
import Order67ElevenAnchorWitnessReplacement
import Order67ElevenAnchorSixTen
import Order67ElevenAnchorSixNineColoring

/-! A small graph-theoretic core for the eleven-anchor, six-residue,
nine-edge case.  In the no-bare-residue-edge branch every residue edge has
an internal triangle witness.  If the three anchor neighborhoods color the
residue and every residue triangle is rainbow, this forces each color class
to be independent. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

/-- Six residue vertices cannot inject into three anchor colors. -/
theorem six_residue_vertices_repeat_three_colors
    {R : Finset (Fin 67)} (hR : R.card = 6) (color : Fin 67 → Fin 3) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ color x = color y := by
  classical
  by_contra hNoPair
  have hInj : Set.InjOn color (R : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hne
    exact hNoPair ⟨x, hx, y, hy, hne, hxy⟩
  have hImage : (R.image color).card = R.card := card_image_iff.mpr hInj
  have hLe : (R.image color).card ≤ (Finset.univ : Finset (Fin 3)).card :=
    card_le_card (image_subset_iff.mpr fun _ _ => mem_univ _)
  rw [hImage] at hLe
  norm_num at hLe
  omega

/-- If every residue edge belongs to a rainbow triangle, then vertices of one
color have no residue edge between them. -/
theorem same_color_residue_vertices_nonadjacent
    {R : Finset (Fin 67)} (color : Fin 67 → Fin 3)
    (hTriangle : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z)
    (hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    {x y : Fin 67} (hx : x ∈ R) (hy : y ∈ R)
    (hxy : color x = color y) : ¬ G.Adj x y := by
  intro hadj
  obtain ⟨z, hz, hxz, hyz⟩ := hEdgeTriangle x hx y hy hadj
  exact (hTriangle x hx y hy z hz hadj hxz hyz).1 hxy

/-- Every color class in the residue is independent under the preceding
triangle hypotheses. -/
theorem residue_color_class_independent
    {R : Finset (Fin 67)} (color : Fin 67 → Fin 3)
    (hTriangle : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z)
    (hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (c : Fin 3) : G.IsIndepSet (R.filter fun x => color x = c : Finset (Fin 67)) := by
  intro x hx y hy _ hxy
  have hxR := (mem_filter.mp hx).1
  have hyR := (mem_filter.mp hy).1
  exact (same_color_residue_vertices_nonadjacent color hTriangle hEdgeTriangle hxR hyR
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) hxy

/-- A residue color class has size at most two when it is non-bare to the
eleven independent anchors: otherwise their union would be a safe 14-set. -/
theorem eleven_anchor_residue_color_class_card_le_two
    {I R : Finset (Fin 67)} (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin 67))) (hISize : I.card = 11)
    (hIR : Disjoint I R) (hNoBare : ∀ x ∈ R, ∀ a ∈ I, ¬ Bare G x a)
    (color : Fin 67 → Fin 3)
    (hTriangle : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z)
    (hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z)
    (c : Fin 3) : (R.filter fun x => color x = c).card ≤ 2 := by
  classical
  let C := R.filter fun x => color x = c
  have hC : G.IsIndepSet (C : Set (Fin 67)) :=
    residue_color_class_independent color hTriangle hEdgeTriangle c
  have hSafe : Safe G (I ∪ C) := by
    constructor
    · rintro x hx y hy z hz ⟨hxy, hxz, hyz⟩
      rcases mem_union.mp hx with hxI | hxC
      · rcases mem_union.mp hy with hyI | hyC
        · rcases mem_union.mp hz with hzI | hzC
          · exact hI hxI hyI hxy.ne hxy
          · exact hI hxI hyI hxy.ne hxy
        · rcases mem_union.mp hz with hzI | hzC
          · exact hI hxI hzI hxz.ne hxz
          · exact hC hyC hzC hyz.ne hyz
      · rcases mem_union.mp hy with hyI | hyC
        · rcases mem_union.mp hz with hzI | hzC
          · exact hI hyI hzI hyz.ne hyz
          · exact hC hxC hzC hxz.ne hxz
        · rcases mem_union.mp hz with hzI | hzC
          · exact hC hxC hyC hxy.ne hxy
          · exact hC hxC hyC hxy.ne hxy
    · intro x hx y hy hbare
      rcases mem_union.mp hx with hxI | hxC
      · rcases mem_union.mp hy with hyI | hyC
        · exact hI hxI hyI hbare.1.ne hbare.1
        · apply hNoBare y (mem_filter.mp hyC).1 x hxI
          exact ⟨hbare.1.symm, fun ⟨w, hwa, hwy⟩ => hbare.2 ⟨w, hwy, hwa⟩⟩
      · rcases mem_union.mp hy with hyI | hyC
        · apply hNoBare x (mem_filter.mp hxC).1 y hyI
          exact hbare
        · exact hC hxC hyC hbare.1.ne hbare.1
  have hDis : Disjoint I C := hIR.mono_right (filter_subset _ _)
  have hCap := hNo14 (I ∪ C) hSafe
  rw [card_union_of_disjoint hDis, hISize] at hCap
  have hCcard : C.card ≤ 2 := by omega
  simpa [C] using hCcard

/-- Once every one of the three color classes has size at most two, a
six-point residue contains a different-colored point beside any repeated
color pair. -/
theorem six_residue_has_other_color
    {R : Finset (Fin 67)} (hR : R.card = 6) (color : Fin 67 → Fin 3)
    (hClass : ∀ c, (R.filter fun x => color x = c).card ≤ 2)
    {x : Fin 67} (hx : x ∈ R) :
    ∃ z ∈ R, color z ≠ color x := by
  have hClassX := hClass (color x)
  have hClassXCard : (R.filter fun z => color z = color x).card < R.card := by omega
  have hNotSub : ¬ R ⊆ R.filter fun z => color z = color x := by
    intro hSub
    have hle := card_le_card hSub
    omega
  obtain ⟨z, hzR, hzNot⟩ := not_subset.mp hNotSub
  refine ⟨z, hzR, ?_⟩
  intro hColor
  exact hzNot (mem_filter.mpr ⟨hzR, hColor⟩)

/-- With six residue vertices and no bare residue edge, a one-private
anchor with any ordinary-unique contact pays strictly more than that count. -/
theorem eleven_six_nine_one_private_strict_cross
    {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (ha : a ∈ I) (hOne : (privateGroup (G := G) I a).card = 1)
    (hR : (residue (G := G) I).card = 6)
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I, ¬ Bare G x y)
    (hq : 0 < (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 1 ≤
      crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  change 0 < U.card at hq
  have hqUpper := eleven_anchor_unique_le_two hG hLocal ha
  change U.card ≤ 2 at hqUpper
  by_cases hqOne : U.card = 1
  · obtain ⟨x, hx⟩ := card_pos.mp hq
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have hEmpty : R.filter (Bare G x) = ∅ := by
      ext y
      simp only [mem_filter, notMem_empty]
      constructor
      · rintro ⟨hyR, hyBare⟩
        exact (hNoBare x hxR y hyR) hyBare
      · intro h
        exact False.elim h
    have hBareZero : (R.filter (Bare G x)).card ≤ 0 := by simp [hEmpty]
    have hCost := eleven_six_one_unique_cross_of_bare_neighbors hG hNo14 hI
      hSize ha hOne hR hx hBareZero
    change 2 ≤ crossContacts (G := G) I R a at hCost
    calc
      U.card + 1 = 2 := by omega
      _ ≤ crossContacts (G := G) I R a := hCost
  · have hqTwo : U.card = 2 := by omega
    have hU : 1 < U.card := lt_of_lt_of_eq (by decide : 1 < 2) hqTwo.symm
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hU
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have hyR : y ∈ R := (mem_filter.mp hy).1
    have hxyAdj : G.Adj x y := two_uniques_adjacent hLocal ha hx hy hxy
    let Bx := T.filter (Bare G x)
    let Wx := T \ insert x Bx
    let By := T.filter (Bare G y)
    let Wy := T \ insert y By
    obtain ⟨hSplitX, _, hIndX⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
    obtain ⟨hSplitY, _, hIndY⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hy
    change T.card = Wx.card + Bx.card + 1 at hSplitX
    change T.card = Wy.card + By.card + 1 at hSplitY
    have hBx : Bx = ∅ := by
      ext z
      simp only [Bx, mem_filter, notMem_empty]
      constructor
      · rintro ⟨hzT, hzx⟩
        exact (hNoBare x hxR z (mem_tenAnchorUntouched.mp hzT).1) hzx
      · intro h
        exact False.elim h
    have hBy : By = ∅ := by
      ext z
      simp only [By, mem_filter, notMem_empty]
      constructor
      · rintro ⟨hzT, hzy⟩
        exact (hNoBare y hyR z (mem_tenAnchorUntouched.mp hzT).1) hzy
      · intro h
        exact False.elim h
    have hWxMem (z : Fin 67) : z ∈ Wx ↔ z ∈ T ∧ z ≠ x := by simp [Wx, Bx, hBx]
    have hWyMem (z : Fin 67) : z ∈ Wy ↔ z ∈ T ∧ z ≠ y := by simp [Wy, By, hBy]
    have hWxClique : G.IsClique (Wx : Set (Fin 67)) := by
      intro u hu v hv huv
      by_contra hnot
      have hPairInd : G.IsIndepSet ({u, v} : Finset (Fin 67)) := by
        intro s hs t ht hst hadj
        simp only [mem_coe, mem_insert, mem_singleton] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact hst rfl
        · exact hnot hadj
        · exact hnot hadj.symm
        · exact hst rfl
      have hPairSub : ({u, v} : Finset (Fin 67)) ⊆ Wx := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hv
      have hBound := hIndX {u, v} hPairSub hPairInd
      change P.card + ({u, v} : Finset (Fin 67)).card ≤ 2 at hBound
      have hPC : P.card = 1 := hOne
      simp [hPC, huv] at hBound
    have hWyClique : G.IsClique (Wy : Set (Fin 67)) := by
      intro u hu v hv huv
      by_contra hnot
      have hPairInd : G.IsIndepSet ({u, v} : Finset (Fin 67)) := by
        intro s hs t ht hst hadj
        simp only [mem_coe, mem_insert, mem_singleton] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact hst rfl
        · exact hnot hadj
        · exact hnot hadj.symm
        · exact hst rfl
      have hPairSub : ({u, v} : Finset (Fin 67)) ⊆ Wy := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hv
      have hBound := hIndY {u, v} hPairSub hPairInd
      change P.card + ({u, v} : Finset (Fin 67)).card ≤ 2 at hBound
      have hPC : P.card = 1 := hOne
      simp [hPC, huv] at hBound
    have hTClique : G.IsClique (T : Set (Fin 67)) := by
      intro u hu v hv huv
      by_cases hux : u = x
      · subst u
        by_cases hvy : v = y
        · subst v
          exact hxyAdj
        · exact hWyClique ((hWyMem x).2 ⟨hu, hxy⟩) ((hWyMem v).2 ⟨hv, hvy⟩) huv
      · by_cases hvx : v = x
        · subst v
          by_cases huy : u = y
          · subst u
            exact hxyAdj.symm
          · exact hWyClique (x := u) (y := x) ((hWyMem u).2 ⟨hu, huy⟩) ((hWyMem x).2 ⟨hv, hxy⟩) huv
        · exact hWxClique ((hWxMem u).2 ⟨hu, hux⟩) ((hWxMem v).2 ⟨hv, hvx⟩) huv
    have hTCard : T.card ≤ 3 := by
      by_cases hSmall : T.card ≤ 3
      · exact hSmall
      · have hFour : 4 ≤ T.card := by omega
        obtain ⟨S, hST, hSCard⟩ := exists_subset_card_eq hFour
        have hSClique : G.IsClique (S : Set (Fin 67)) := by
          intro u hu v hv huv
          exact hTClique (hST hu) (hST hv) huv
        have hNClique : G.IsNClique 4 S := ⟨hSClique, hSCard⟩
        exact False.elim (hG S hNClique)
    have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
    change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
    change R.card = 6 at hR
    have hCross3 : 3 ≤ crossContacts (G := G) I R a := by omega
    rw [hqTwo]
    omega

/-- A two-private anchor with one ordinary-unique contact has cross cost at
least five when the six-residue graph has no bare edge. -/
theorem eleven_six_nine_two_private_unique_cross
    {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hTwo : (privateGroup (G := G) I a).card = 2)
    (hR : (residue (G := G) I).card = 6)
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I, ¬ Bare G x y)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    5 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hPcard : P.card = 2 := by simpa [P] using hTwo
  have hxR : x ∈ R := (mem_filter.mp hx).1
  obtain ⟨hSplit, _, hInd⟩ := eleven_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hSplit
  have hBEmpty : B = ∅ := by
    ext z
    simp only [B, mem_filter, notMem_empty]
    constructor
    · rintro ⟨hzT, hzx⟩
      exact (hNoBare x hxR z (mem_tenAnchorUntouched.mp hzT).1) hzx
    · intro h
      exact False.elim h
  have hWEmpty : W = ∅ := by
    by_cases hW : W = ∅
    · exact hW
    · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hW
      have hSingletonInd : G.IsIndepSet ({z} : Finset (Fin 67)) := by
        intro u hu v hv hne hadj
        simp only [mem_coe, mem_singleton] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      have hBound := hInd {z} (singleton_subset_iff.mpr hz) hSingletonInd
      change P.card + 1 ≤ 2 at hBound
      rw [hPcard] at hBound
      omega
  have hTCard : T.card = 1 := by
    rw [hWEmpty, hBEmpty] at hSplit
    simpa using hSplit
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 6 at hR
  rw [hR, hTCard] at hSpend
  change 5 ≤ crossContacts (G := G) I R a
  omega

/-- The exact six-vertex, nine-edge physical ledger: strict positive-unique
row costs force zero ordinary uniques and saturate both remaining budgets. -/
theorem eleven_six_nine_exact_ledger_from_rows
    {I : Finset (Fin 67)} (base q : Fin 67 → Nat) (ord : Nat)
    (cross : Fin 67 → Nat)
    (hOrd : 12 ≤ ord + ∑ a ∈ I, q a)
    (hBudget : ord + ∑ a ∈ I, cross a ≤ 60)
    (hBase : 48 ≤ ∑ a ∈ I, base a)
    (hRow : ∀ a ∈ I, base a + q a + (if q a = 0 then 0 else 1) ≤ cross a) :
    (∑ a ∈ I, q a) = 0 ∧ ord = 12 ∧ (∑ a ∈ I, cross a) = 48 := by
  classical
  let Q := ∑ a ∈ I, q a
  let E := ∑ a ∈ I, (if q a = 0 then 0 else 1)
  let B := ∑ a ∈ I, base a
  let C := ∑ a ∈ I, cross a
  have hRows : B + Q + E ≤ C := by
    have hs := sum_le_sum (s := I) (fun a ha => hRow a ha)
    simp only [sum_add_distrib] at hs
    change B + Q + E ≤ C
    exact hs
  have hQPosExtra : 0 < Q → 1 ≤ E := by
    intro hQ
    have hSome : ∃ a ∈ I, 0 < q a :=
      (Finset.sum_pos_iff_of_nonneg (fun a _ => Nat.zero_le (q a))).mp hQ
    obtain ⟨a, ha, hqa⟩ := hSome
    have hE : 0 < E :=
      (Finset.sum_pos_iff_of_nonneg (fun a _ => Nat.zero_le (if q a = 0 then 0 else 1))).mpr
        ⟨a, ha, by simp [hqa.ne']⟩
    omega
  have hQZero : Q = 0 := by
    by_contra hQne
    have hQ : 0 < Q := by omega
    have hE := hQPosExtra hQ
    have hCross : 49 + Q ≤ C := by omega
    have hOrd' : 12 ≤ ord + Q := by simpa [Q] using hOrd
    have hBudget' : ord + C ≤ 60 := by simpa [C] using hBudget
    omega
  have hOrdExact : ord = 12 := by
    have hOrd' : 12 ≤ ord := by simpa [Q, hQZero] using hOrd
    have hBudget' : ord + C ≤ 60 := by simpa [C] using hBudget
    have hCrossLower : 48 ≤ C := by omega
    omega
  have hCrossExact : C = 48 := by
    have hBudget' : ord + C ≤ 60 := by simpa [C] using hBudget
    omega
  exact ⟨by simpa [Q] using hQZero, hOrdExact, by simpa [C] using hCrossExact⟩

open Classical in
/-- Physical row wrapper for the no-bare six-vertex, nine-edge branch.
The only profile inputs are the zero-group exclusion and the 48-unit base
cross count; the strict row surpluses are derived from the untouched splits. -/
theorem eleven_anchor_six_nine_no_bare_physical_ledger
    {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I, ¬ Bare G x y)
    (hNoZero : ∀ a ∈ I, (privateGroup (G := G) I a).card ≠ 0)
    (hBase : 48 ≤ ∑ a ∈ I,
      (if (privateGroup (G := G) I a).card = 2 then 3
       else if (privateGroup (G := G) I a).card = 3 then 6 else 0)) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I (residue (G := G) I) a).card) = 0 ∧
      (∑ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card) = 12 ∧
      (∑ a ∈ I, crossContacts (G := G) I (residue (G := G) I) a) = 48 ∧
      ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card ≤ 2 := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := fun a => crossContacts (G := G) I R a
  let base := fun a => if p a = 2 then 3 else if p a = 3 then 6 else 0
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  have hPoint (a : Fin 67) (ha : a ∈ I) :
      base a + q a + (if q a = 0 then 0 else 1) ≤ cross a := by
    have hp : p a ≤ 3 := by simpa [p] using eleven_anchor_private_size_le_three hNo14 hI hSize ha
    have hc := eleven_anchor_unique_caps hG hNo14 hI hLocal hSize ha
    change p a + q a ≤ 3 ∧ q a ≤ 2 ∧ (p a = 2 → q a ≤ 1) ∧ (p a = 3 → q a = 0) at hc
    interval_cases hp' : p a
    · have hz := hNoZero a ha
      exact False.elim (hz hp')
    · by_cases hq0 : q a = 0
      · simp [base, p, q, cross, hp', hq0]
      · have hqpos : 0 < q a := Nat.pos_of_ne_zero hq0
        have hcost := eleven_six_nine_one_private_strict_cross hG hNo14 hI hLocal hSize ha
          (by simpa [p] using hp') hR hNoBare hqpos
        simpa [base, p, q, cross, hp', hq0] using hcost
    · by_cases hq0 : q a = 0
      · have hcost := eleven_anchor_size_two_cross_cost hG hNo14 hI hSize ha
          (by simpa [p] using hp')
        change R.card - 3 ≤ cross a at hcost
        have hcost' : 3 ≤ cross a := by
          rw [hR] at hcost
          norm_num at hcost
          exact hcost
        simpa [base, p, q, cross, hp', hq0] using hcost'
      · have hq1 : q a = 1 := by have hle := hc.2.2.1 rfl; omega
        have hqpos : 0 < q a := by rw [hq1]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simpa [q] using hqpos)
        have hcost := eleven_six_nine_two_private_unique_cross hNo14 hI hSize ha
          (by simpa [p] using hp') hR hNoBare hx
        simpa [base, p, q, cross, hp', hq1] using hcost
    · have hq0 : q a = 0 := hc.2.2.2 rfl
      have hcost := eleven_anchor_size_three_cross_cost hG hNo14 hI hSize ha
        (by simpa [p] using hp')
      change max R.card (2 * R.card - 6) ≤ cross a at hcost
      have hcost' : 6 ≤ cross a := by
        rw [hR] at hcost
        norm_num at hcost
        exact hcost
      simpa [base, p, q, cross, hp', hq0] using hcost'
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  let Q := ∑ a ∈ I, q a
  let C := ∑ a ∈ I, cross a
  have hOrdRaw : 2 * R.card ≤ ord + Q := by
    simpa [R, q, ord, Q] using hPhys.2.1
  have hOrd : 12 ≤ ord + Q := by
    rw [hR] at hOrdRaw
    omega
  have hBudgetRaw := hPhys.2.2
  change 2 * (G.induce (R : Set (Fin 67))).edgeFinset.card + ord + C ≤ 13 * R.card at hBudgetRaw
  have hBudget : ord + C ≤ 60 := by
    rw [hE, hR] at hBudgetRaw
    norm_num at hBudgetRaw
    omega
  have hLed := eleven_six_nine_exact_ledger_from_rows base q ord cross hOrd hBudget hBase hPoint
  have hOrdCap := ten_anchor_exact_ordinary_contacts_le_two hLocal (by
    change ord + Q = 2 * R.card
    have hQzero : Q = 0 := by simpa [Q] using hLed.1
    rw [hLed.2.1, hQzero, hR])
  exact ⟨hLed.1, hLed.2.1, hLed.2.2, hOrdCap⟩

open Classical in
/-- Colored replacement closure for the six-point residue. The three anchors
label the missing ordinary contact at each residue vertex. Rainbow residue
triangles make each color class independent; a repeated color pair and a
vertex of another color then replace one singleton-private anchor. -/
theorem eleven_anchor_six_nine_colored_replacement
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (a : Fin 3 → Fin 67) (color : Fin 67 → Fin 3)
    (haI : ∀ j, a j ∈ I) (haInj : Function.Injective a)
    (hSingleton : ∀ j, (privateGroup (G := G) I (a j)).card = 1)
    (hPattern : ∀ x ∈ residue (G := G) I, ∀ j,
      (G.Adj x (a j) ↔ color x ≠ j))
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I,
      ¬ Bare G x y)
    (hOutside : ∀ x ∈ residue (G := G) I, ∀ b ∈ I,
      (∀ j, a j ≠ b) → ¬ G.Adj x b)
    (hEdgeTriangle : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I,
      G.Adj x y → ∃ z ∈ residue (G := G) I, G.Adj x z ∧ G.Adj y z) : False := by
  let R := residue (G := G) I
  have hThirdLabel (c d : Fin 3) : ∃ j : Fin 3, j ≠ c ∧ j ≠ d := by
    by_contra h
    push_neg at h
    have hSub : (Finset.univ : Finset (Fin 3)) ⊆ {c, d} := by
      intro j hj
      have hjcd : j = c ∨ j = d := by
        by_cases hjc : j = c
        · exact Or.inl hjc
        · exact Or.inr (h j hjc)
      simpa using hjcd
    have hCard := card_le_card hSub
    have hUniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hPair : ({c, d} : Finset (Fin 3)).card ≤ 2 := by
      fin_cases c <;> fin_cases d <;> decide
    omega
  have hRainbow : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R,
      G.Adj x y → G.Adj x z → G.Adj y z →
      color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z := by
    intro x hx y hy z hz hxy' hxz' hyz'
    have hPairDifferent {u v w : Fin 67} (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R)
        (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : color u ≠ color v := by
      intro hSame
      obtain ⟨j, hju, hjw⟩ := hThirdLabel (color u) (color w)
      have hAdjU : G.Adj u (a j) := (hPattern u hu j).2 hju.symm
      have hAdjV : G.Adj v (a j) := (hPattern v hv j).2 (by simpa [hSame] using hju.symm)
      have hAdjW : G.Adj w (a j) := (hPattern w hw j).2 hjw.symm
      have hTriangle : G.IsNClique 3 ({u, v, w} : Finset (Fin 67)) :=
        is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
      have hClique4 : G.IsNClique 4 (insert (a j) ({u, v, w} : Finset (Fin 67))) :=
        hTriangle.insert (a := a j) (by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact hAdjU.symm
          · exact hAdjV.symm
          · exact hAdjW.symm)
      exact hG _ hClique4
    exact ⟨hPairDifferent hx hy hz hxy' hxz' hyz',
      hPairDifferent hx hz hy hxz' hxy' hyz'.symm,
      hPairDifferent hy hz hx hyz' hxy'.symm hxz'.symm⟩
  have hNoBareRI : ∀ x ∈ R, ∀ b ∈ I, ¬ Bare G x b := by
    intro x hx b hb hbare
    exact residue_misses_anchors hx b hb hbare
  have hClass : ∀ c : Fin 3, (R.filter fun x => color x = c).card ≤ 2 := by
    intro c
    exact eleven_anchor_residue_color_class_card_le_two hNo14 hI hSize
      (disjoint_left.mpr fun x hxI hxR => (mem_residue.mp (by simpa [R] using hxR)).1 hxI)
      hNoBareRI color hRainbow hEdgeTriangle c
  obtain ⟨x, hx, y, hy, hxy, hxyColor⟩ :=
    six_residue_vertices_repeat_three_colors hR color
  obtain ⟨z, hz, hzColor⟩ := six_residue_has_other_color hR color hClass hx
  let J : Finset (Fin 67) := {x, y, z}
  have hxz : x ≠ z := by intro h; subst z; exact hzColor rfl
  have hyz : y ≠ z := by
    intro h
    subst z
    exact hzColor hxyColor.symm
  have hJcard : J.card = 3 := by simp [J, hxy, hxz, hyz]
  have hJsub : J ⊆ R := by
    intro w hw
    simp only [J, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  obtain ⟨e, heX, heZ⟩ := hThirdLabel (color x) (color z)
  let T := privateGroup (G := G) I (a e)
  have hAe : a e ∈ I := haI e
  have hTcard : T.card = 1 := by simpa [T] using hSingleton e
  have hTsub : T ⊆ privateGroup (G := G) I (a e) := by simp [T]
  have hSameXY : ¬ G.Adj x y :=
    same_color_residue_vertices_nonadjacent color hRainbow hEdgeTriangle hx hy hxyColor
  have hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3 := by
    intro K hK hClique
    have hKsub : K ⊆ J := fun w hw => hK hw
    have hKeq : K = J := eq_of_subset_of_card_le hKsub (by rw [hJcard, hClique.2])
    have hxK : x ∈ K := by rw [hKeq]; simp [J]
    have hyK : y ∈ K := by rw [hKeq]; simp [J]
    exact hSameXY (hClique.1 hxK hyK hxy)
  have hWitness : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v →
      ∃ w, G.Adj w u ∧ G.Adj w v := by
    intro u hu v hv huv
    have huR := hJsub hu
    have hvR := hJsub hv
    by_contra hNoWitness
    exact hNoBare u huR v hvR ⟨huv, hNoWitness⟩
  have hMiss : ∀ u ∈ J, ∀ t ∈ T, ¬ G.Adj u t := by
    intro u hu t ht hadj
    have huR := hJsub hu
    have huColor : color u ≠ e := by
      have huCases : u = x ∨ u = y ∨ u = z := by simpa [J] using hu
      rcases huCases with h | h | h
      · subst u; exact heX.symm
      · subst u; simpa [hxyColor] using heX.symm
      · subst u; exact heZ.symm
    have hAnchorAdj : G.Adj u (a e) := (hPattern u huR e).2 huColor
    have hBare := privateGroup_bare ht
    exact hBare.2 ⟨u, hAnchorAdj, hadj⟩
  have hBlocked : ∀ b ∈ I.erase (a e), ∀ u ∈ J, ∀ v ∈ J,
      G.Adj u v → ¬ (G.Adj b u ∧ G.Adj b v) := by
    intro b hb u hu v hv huv hbu
    by_cases hIn : ∃ j : Fin 3, b = a j
    · obtain ⟨j, rfl⟩ := hIn
      have hje : j ≠ e := by
        intro h
        subst j
        exact (mem_erase.mp hb).1 rfl
      have hAdjColor (w : Fin 67) (hw : w ∈ R) :
          G.Adj w (a j) ↔ color w ≠ j := hPattern w hw j
      have huColor : color u ≠ j := (hAdjColor u (hJsub hu)).mp hbu.1.symm
      have hvColor : color v ≠ j := (hAdjColor v (hJsub hv)).mp hbu.2.symm
      have hJcolors : u = x ∨ u = y ∨ u = z := by simpa [J] using hu
      have hKcolors : v = x ∨ v = y ∨ v = z := by simpa [J] using hv
      by_cases hjx : j = color x
      · subst j
        have huNotX : u ≠ x := by intro h; subst u; exact huColor rfl
        have huNotY : u ≠ y := by intro h; subst u; exact huColor hxyColor.symm
        have huZ : u = z := by
          rcases hJcolors with h | h | h
          · exact False.elim (huNotX h)
          · exact False.elim (huNotY h)
          · exact h
        have hvNotX : v ≠ x := by intro h; subst v; exact hvColor rfl
        have hvNotY : v ≠ y := by intro h; subst v; exact hvColor hxyColor.symm
        have hvZ : v = z := by
          rcases hKcolors with h | h | h
          · exact False.elim (hvNotX h)
          · exact False.elim (hvNotY h)
          · exact h
        subst u
        subst v
        exact G.irrefl huv
      · have hjz : j = color z := by
          by_contra h
          have hjxv : j.val ≠ (color x).val := by
            intro hv
            exact hjx (Fin.ext hv)
          have hjzv : j.val ≠ (color z).val := by
            intro hv
            exact h (Fin.ext hv)
          have hexv : e.val ≠ (color x).val := by
            intro hv
            exact heX (Fin.ext hv)
          have hezv : e.val ≠ (color z).val := by
            intro hv
            exact heZ (Fin.ext hv)
          have hjev : j.val ≠ e.val := by
            intro hv
            exact hje (Fin.ext hv)
          omega
        subst j
        have huNotZ : u ≠ z := by intro h; subst u; exact huColor rfl
        have huXY : u = x ∨ u = y := by
          rcases hJcolors with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (huNotZ h)
        have hvNotZ : v ≠ z := by intro h; subst v; exact hvColor rfl
        have hvXY : v = x ∨ v = y := by
          rcases hKcolors with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hvNotZ h)
        rcases huXY with rfl | rfl <;> rcases hvXY with rfl | rfl
        · exact G.irrefl huv
        · exact hSameXY huv
        · exact hSameXY huv.symm
        · exact G.irrefl huv
    · have hNotAnchor : ∀ j : Fin 3, a j ≠ b := by
        intro j hj
        exact hIn ⟨j, hj.symm⟩
      exact (hOutside u (hJsub hu) b (mem_of_mem_erase hb) hNotAnchor) hbu.1.symm
  have hBound := eleven_anchor_witness_replacement_budget
    hNo14 hI hSize hAe hJsub hTsub hTri hWitness hMiss hBlocked
  omega

open Classical in
private theorem eleven_nine_graph28_edge_has_triangle :
    ∀ x y : Fin 6, (elevenNineGraph 28).Adj x y →
      ∃ z : Fin 6, (elevenNineGraph 28).Adj x z ∧ (elevenNineGraph 28).Adj y z := by
  decide +kernel

open Classical in
theorem eleven_nine_no_bare_excluded_of_labels
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph 28).Adj x y) : False := by
  have hProf := eleven_nine_two_triangle_profile hNo14 hG hI hLocal hSize hCut hR hE
    (1 : Fin 2) e (by simpa [elevenNineTwoTriangleLabel] using hAdj)
  obtain ⟨a, ha, hAll⟩ := eleven_anchor_three_one_private_labels hG hNo14 hI hSize hProf
  obtain ⟨color, hColors, _⟩ := eleven_nine_two_triangle_colors hG hNo14 hI hSize
    (1 : Fin 2) e (by simpa [elevenNineTwoTriangleLabel] using hAdj) a hAll
  let R := residue (G := G) I
  let colorR : Fin 67 → Fin 3 := fun x => if hx : x ∈ R then color (e.symm ⟨x, hx⟩) else 0
  have hPattern : ∀ x ∈ R, ∀ j, G.Adj x (a j) ↔ colorR x ≠ j := by
    intro x hx j
    let v := e.symm ⟨x, hx⟩
    have hv : (e v).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have h : G.Adj (e v).val (a j) ↔ color v ≠ j := by
      constructor
      · intro hadj
        exact (hColors v j).mp hadj.symm
      · intro hcolor
        exact ((hColors v j).mpr hcolor).symm
    rw [hv] at h
    simpa [colorR, R, hx, v] using h
  have hOutside : ∀ x ∈ R, ∀ b ∈ I, (∀ j, a j ≠ b) → ¬ G.Adj x b := by
    intro x hx b hb hnot hadj
    obtain ⟨j, hj⟩ := hAll b hb x hx hadj.symm
    exact hnot j hj.symm
  have hEdgeTriangle : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
      ∃ z ∈ R, G.Adj x z ∧ G.Adj y z := by
    intro x hx y hy hxy
    let u := e.symm ⟨x, hx⟩
    let v := e.symm ⟨y, hy⟩
    have hu : (e u).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hv : (e v).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hGraphAdj : (elevenNineGraph 28).Adj u v :=
      (hAdj u v).mp (by simpa [hu, hv] using hxy)
    obtain ⟨w, huw, hvw⟩ := eleven_nine_graph28_edge_has_triangle u v hGraphAdj
    exact ⟨(e w).val, (e w).property, by simpa [hu] using (hAdj u w).mpr huw, by simpa [hv] using (hAdj v w).mpr hvw⟩
  have hNoBare : ∀ x ∈ R, ∀ y ∈ R, ¬ Bare G x y := by
    intro x hx y hy hbare
    obtain ⟨z, hz, hxz, hyz⟩ := hEdgeTriangle x hx y hy hbare.1
    exact hbare.2 ⟨z, hxz.symm, hyz.symm⟩
  have hAnchors : ∀ j, a j ∈ I ∧ (privateGroup (G := G) I (a j)).card = 1 := by
    intro j
    obtain ⟨hj, hOne⟩ := ha j
    exact ⟨hj, by simpa using hOne⟩
  exact eleven_anchor_six_nine_colored_replacement hG hNo14 hI hSize hR a colorR
    (fun j => (hAnchors j).1) a.injective (fun j => (hAnchors j).2)
    hPattern hNoBare hOutside hEdgeTriangle
/-- Exact local wrapper for the final color-class replacement.  The geometric
part of the no-bare e9 branch supplies these four finite-set conditions. -/
theorem eleven_anchor_color_triple_replacement_contradiction
    {I J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJsub : J ⊆ residue (G := G) I) (hTsub : T ⊆ privateGroup (G := G) I a)
    (hJcard : J.card = 3) (hTcard : T.card = 1)
    (hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3)
    (hWitness : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y →
      ∃ w, G.Adj w x ∧ G.Adj w y)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) : False := by
  have hBound := eleven_anchor_witness_replacement_budget
    hNo14 hI hSize ha hJsub hTsub hTri hWitness hMiss hBlocked
  omega

end Erdos151.Order67
