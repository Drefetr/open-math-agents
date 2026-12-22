import Order67ThirteenHighTenGradeEightFiveHighExtraLuna

/-! The `(8,4)` row has no nonbare ordinary low neighbor. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open Erdos151.Order67.RankTenJoint
open Erdos151.Order67.ThirteenHighTen
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem grade_eight_raw_cap_four
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 8) (I : Finset (Fin 67)) :
    (∑ z ∈ I, bareDegree G z) ≤ 5 * I.card + 3 * (I ∩ H).card := by
  have hHi : (∑ z ∈ I ∩ H, bareDegree G z) ≤ 8 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I ∩ H)
      (fun z hz => hHigh z (mem_inter.mp hz).2)
  have hLo : (∑ z ∈ I \ H, bareDegree G z) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H)
      (fun z hz => hLow z (mem_sdiff.mp hz).2)
  have hSum := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  have hCard := card_sdiff_add_card_inter I H
  omega

/-- A nonbare low neighbor appended to the bare eight gives a forbidden local
nine, or a ten whose equality case violates the marked low-spoke budget. -/
theorem grade_eight_four_no_nonbare_low_neighbor
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGradeLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hGradeHigh : ∀ z ∈ H, 6 ≤ bareDegree G z ∧ bareDegree G z ≤ 8)
    (h86 : ∀ z ∈ H, bareDegree G z = 8 → ElevenHighThirteen.spokes G H z ≤ 5)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8)
    (hc : ElevenHighThirteen.spokes G H u = 4)
    (hx : G.Adj u x) (hxLow : x ∉ H) (hxNB : ¬ Bare G u x) : False := by
  classical
  let A : Finset (Fin 67) := univ.filter (Bare G u)
  let I : Finset (Fin 67) := insert x A
  have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
  have hxA : x ∉ A := fun h => hxNB (mem_filter.mp h).2
  have hAind : G.IsIndepSet A := by simpa [A] using bareNeighbors_independent G univ u
  have hMiss (a : Fin 67) (ha : a ∈ A) : ¬ G.Adj x a := by
    intro hxa
    exact (mem_filter.mp ha).2.2 ⟨x, hx.symm, hxa⟩
  have hIind : G.IsIndepSet (↑I : Set (Fin 67)) := by
    simpa [I] using indep_insert_of_misses hAind hMiss
  have hI9 : I.card = 9 := by simp [I, hxA, hAcard]
  have hAhigh : (A ∩ H).card = 4 := by
    have hSet : A ∩ H = H.filter (Bare G u) := by
      ext z
      simp [A, and_comm]
    have hSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) u
    rw [hb, hc] at hSplit
    have hCount : bareContacts G H u = 4 := by omega
    have hEq : (A ∩ H).card = bareContacts G H u := by
      rw [hSet]
      rfl
    rw [hEq, hCount]
  have hWidth9 : (I ∩ H).card ≤ 4 := by
    have hSub : I ∩ H ⊆ A ∩ H := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzI, hzH⟩
      rcases mem_insert.mp hzI with hzx | hzA
      · subst z
        exact (hxLow hzH).elim
      · exact mem_inter.mpr ⟨hzA, hzH⟩
    exact (card_le_card hSub).trans_eq hAhigh
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with hux | huA
    · subst x
      exact G.loopless.irrefl u hx
    · exact G.loopless.irrefl u (mem_filter.mp huA).2.1
  have hKeep9 : 8 ≤ bareContacts G I u := by
    have hSub : A ⊆ I.filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem hz, (mem_filter.mp hz).2⟩
    have hCard : 8 ≤ (I.filter (Bare G u)).card := by
      rw [← hAcard]
      exact card_le_card hSub
    simpa [bareContacts] using hCard
  have hRaw9 : (∑ z ∈ I, bareDegree G z) ≤ 57 := by
    have h := grade_eight_raw_cap_four hGradeLow (fun z hz => (hGradeHigh z hz).2) I
    omega
  by_cases hLoc9 : OrdinaryLocal G I
  · have hFloor := effective_floor_at_local_nine ctx.fourFree ctx.no14 hIind hLoc9 hI9
    have hEq := bareDegree_sum_eq_effective_add_excess hIind
    change (∑ z ∈ I, bareDegree G z) =
      (∑ z ∈ univ \ I, min (bareContacts G I z) 2) +
        ∑ z ∈ univ \ I, (bareContacts G I z - 2) at hEq
    have hEx := single_le_sum (s := univ \ I)
      (f := fun z => bareContacts G I z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    have hEx' : 6 ≤ ∑ z ∈ univ \ I, (bareContacts G I z - 2) := by
      have h := hKeep9
      omega
    omega
  · obtain ⟨K, hKind, hStep⟩ := exists_ordinary_enlargement_step hIind hLoc9
    have hK10 : K.card = 10 := by rw [hStep.size, hI9]
    have hKloc : OrdinaryLocal G K :=
      ordinary_local_of_maximum_independent hKind (hK10.trans hAlpha.symm)
    have hKwidth : (K ∩ H).card ≤ 6 := by
      calc
        (K ∩ H).card ≤ (I ∩ H).card + 2 := AtMostFiveHigh.step_high_bound (H := H) hStep
        _ ≤ 6 := by omega
    have hLost : (A \ K).card ≤ 1 := by
      have hsub : A \ K ⊆ I \ K := sdiff_subset_sdiff_left K (show A ⊆ I from by
        intro z hz
        exact mem_insert_of_mem hz)
      exact (card_le_card hsub).trans hStep.lost
    have hPart := card_sdiff_add_card_inter A K
    have hAK : (A ∩ K).card ≤ (K.filter (Bare G u)).card := by
      apply card_le_card
      intro z hz
      have hzA := (mem_inter.mp hz).1
      have hzK := (mem_inter.mp hz).2
      exact mem_filter.mpr ⟨hzK, (mem_filter.mp hzA).2⟩
    have hKeepK : 7 ≤ bareContacts G K u := by
      change 7 ≤ (K.filter (Bare G u)).card
      have hA8 : A.card = 8 := hAcard
      rw [hA8] at hPart
      omega
    have hUK : u ∉ K := by
      intro huK
      have hPos : 0 < (K.filter (Bare G u)).card := by
        change 0 < bareContacts G K u
        omega
      obtain ⟨z, hz⟩ := card_pos.mp hPos
      have hne : u ≠ z := by
        intro he
        subst z
        exact G.loopless.irrefl u (mem_filter.mp hz).2.1
      exact hKind huK (mem_filter.mp hz).1 hne (mem_filter.mp hz).2.1
    have hKeepLow : 3 ≤ bareContacts G (K \ H) u := by
      let L : Finset (Fin 67) := (lows H).filter (Bare G u)
      have hLcard : L.card = 4 := by simpa [L, ElevenHighThirteen.spokes, bareContacts] using hc
      have hLsub : L ⊆ I := by
        intro z hz
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
      have hLlost : (L \ K).card ≤ 1 := by
        have hsub : L \ K ⊆ I \ K := sdiff_subset_sdiff_left K hLsub
        exact (card_le_card hsub).trans hStep.lost
      have hLpart := card_sdiff_add_card_inter L K
      have hLinter : (L ∩ K).card ≤ ((K \ H).filter (Bare G u)).card := by
        apply card_le_card
        intro z hz
        have hzL := (mem_inter.mp hz).1
        have hzK := (mem_inter.mp hz).2
        have hzLow := (mem_filter.mp hzL).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzK, (mem_sdiff.mp hzLow).2⟩,
          (mem_filter.mp hzL).2⟩
      change 3 ≤ ((K \ H).filter (Bare G u)).card
      rw [hLcard] at hLpart
      omega
    have hRawK : (∑ z ∈ K, bareDegree G z) ≤ 68 := by
      have h := grade_eight_raw_cap_four hGradeLow (fun z hz => (hGradeHigh z hz).2) K
      omega
    have hFloorK := effective_floor_at_local_ten ctx.fourFree ctx.no14 hKind hKloc hK10
    have hExK := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hUK⟩)
    have hExK' : 5 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
      have h := hKeepK
      omega
    have hEqK := bareDegree_sum_eq_effective_add_excess hKind
    change (∑ z ∈ K, bareDegree G z) =
      (∑ z ∈ univ \ K, min (bareContacts G K z) 2) +
        ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hEqK
    have hRawLower : 68 ≤ ∑ z ∈ K, bareDegree G z := by omega
    have hWidthEq : (K ∩ H).card = 6 := by
      have hCap := grade_eight_raw_cap_four hGradeLow (fun z hz => (hGradeHigh z hz).2) K
      omega
    have hGradeEq : ∀ z ∈ K ∩ H, bareDegree G z = 8 := by
      intro z hz
      by_contra hne
      have hzle : bareDegree G z ≤ 7 := by have h := (hGradeHigh z (mem_inter.mp hz).2).2; omega
      have hOther : (∑ y ∈ (K ∩ H).erase z, bareDegree G y) ≤
          8 * ((K ∩ H).erase z).card := by
        simpa [Nat.mul_comm] using sum_le_sum (s := (K ∩ H).erase z)
          (fun y hy => (hGradeHigh y (mem_inter.mp (mem_of_mem_erase hy)).2).2)
      have hErase := sum_erase_add (K ∩ H) (bareDegree G) hz
      have hCardErase := card_erase_of_mem hz
      have hHi : (∑ y ∈ K ∩ H, bareDegree G y) ≤ 8 * (K ∩ H).card - 1 := by
        rw [← hErase]
        omega
      have hLo : (∑ y ∈ K \ H, bareDegree G y) ≤ 5 * (K \ H).card := by
        simpa [Nat.mul_comm] using sum_le_sum (s := K \ H)
          (fun y hy => hGradeLow y (mem_sdiff.mp hy).2)
      have hSum := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
      rw [sdiff_inter_self_left] at hSum
      have hCard := card_sdiff_add_card_inter K H
      omega
    have hDeficit : 12 ≤ spokeDeficit G H K := by
      unfold spokeDeficit
      have hEach (z : Fin 67) (hz : z ∈ K ∩ H) :
          2 ≤ 7 - ElevenHighThirteen.spokes G H z := by
        have hbz := hGradeEq z hz
        have hcz := h86 z (mem_inter.mp hz).2 hbz
        omega
      have hSum := sum_le_sum hEach
      simp only [sum_const, smul_eq_mul, hWidthEq] at hSum
      omega
    have hBounds := simple_root_bounds ctx hH hAlpha
      (fun z hz => by have h := (hGradeHigh z hz).1; omega)
      hKind hKloc (mem_sdiff.mpr ⟨hu, hUK⟩)
      (f := 13) (r := 7) (q := 3)
      (by have h := (local_nine_or_ten_floors ctx hKind hKloc).2 hK10; omega)
      (by omega) (by omega)
    omega

/-- The low-neighbor table for `(8,4)` is exact: ordinary low contacts equal
the four bare spokes. -/
theorem grade_eight_four_low_contacts_eq_four
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGradeLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hGradeHigh : ∀ z ∈ H, 6 ≤ bareDegree G z ∧ bareDegree G z ≤ 8)
    (h86 : ∀ z ∈ H, bareDegree G z = 8 → ElevenHighThirteen.spokes G H z ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8)
    (hc : ElevenHighThirteen.spokes G H u = 4) :
    ordinaryContacts G (lows H) u = 4 := by
  classical
  let E := low_ordinary_extra_neighbors G H u
  have hE0 : E = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hxN : x ∈ (lows H).filter (G.Adj u) := (mem_sdiff.mp hx).1
    have hxLow : x ∉ H := (mem_filter.mp hxN).1 |> fun h => (mem_sdiff.mp h).2
    have hxAdj : G.Adj u x := (mem_filter.mp hxN).2
    have hxNB : ¬ Bare G u x := by
      intro hxBare
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_filter.mp hxN).1, hxBare⟩)
    exact grade_eight_four_no_nonbare_low_neighbor ctx hH hAlpha hGradeLow hGradeHigh
      h86 hu hb hc hxAdj hxLow hxNB
  let B : Finset (Fin 67) := (lows H).filter (Bare G u)
  let N : Finset (Fin 67) := (lows H).filter (G.Adj u)
  have hBcard : B.card = 4 := by simpa [B, ElevenHighThirteen.spokes, bareContacts] using hc
  have hDisj : Disjoint B E := by
    apply Finset.disjoint_left.mpr
    intro z hzB hzE
    exact (mem_sdiff.mp hzE).2 (mem_filter.mpr ⟨(mem_filter.mp hzB).1,(mem_filter.mp hzB).2⟩)
  have hUnion : N = B ∪ E := by
    ext z
    change z ∈ (lows H).filter (G.Adj u) ↔
      z ∈ (lows H).filter (Bare G u) ∪
        (((lows H).filter (G.Adj u)) \ ((lows H).filter (Bare G u)))
    simp only [mem_filter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hzLow, hzAdj⟩
      by_cases hzBare : Bare G u z
      · exact Or.inl ⟨hzLow, hzBare⟩
      · exact Or.inr ⟨⟨hzLow, hzAdj⟩, fun hzB => hzBare hzB.2⟩
    · rintro (⟨hzLow, hzBare⟩ | ⟨⟨hzLow, hzAdj⟩, _⟩)
      · exact ⟨hzLow, hzBare.1⟩
      · exact ⟨hzLow, hzAdj⟩
  have hNcard : N.card = 4 := by
    rw [hUnion, card_union_of_disjoint hDisj, hE0]
    simp [hBcard]
  change N.card = 4
  exact hNcard

#print axioms grade_eight_four_no_nonbare_low_neighbor
#print axioms grade_eight_four_low_contacts_eq_four
end Erdos151.Order67.RankTenLowDegreeLuna
