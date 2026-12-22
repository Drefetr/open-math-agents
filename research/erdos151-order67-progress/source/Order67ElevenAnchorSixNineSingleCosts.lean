import Order67ElevenAnchorSixNineSingleFinite

/-! Unique-contact crossing costs for the two single-triangle shapes. -/
namespace Erdos151.Order67.ElevenNineSingle

open Finset SimpleGraph TwelveAnchorFloor

noncomputable section

variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {k : Fin 2}

abbrev R (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) := residue (G := G) I

open Classical in
structure Context (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (k : Fin 2) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  indep : G.IsIndepSet I
  localI : OrdinaryLocal G I
  size : I.card = 11
  residueSize : (R G I).card = 6
  edgeCount : (G.induce (R G I : Set (Fin 67))).edgeFinset.card = 9
  e : Fin 6 ≃ (R G I : Set (Fin 67))
  adj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph (label k)).Adj x y

abbrev Context.v (c : Context G I k) (x : Fin 6) : Fin 67 := (c.e x).val

theorem Context.mem (c : Context G I k) (x : Fin 6) : c.v x ∈ R G I := (c.e x).property

theorem Context.inj (c : Context G I k) : Function.Injective c.v :=
  fun _ _ h => c.e.injective (Subtype.ext h)

theorem Context.labelOf (c : Context G I k) {x : Fin 67} (hx : x ∈ R G I) :
    ∃ u, c.v u = x :=
  ⟨c.e.symm ⟨x, hx⟩, congrArg Subtype.val (c.e.apply_symm_apply ⟨x, hx⟩)⟩

abbrev privateSize (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  (privateGroup (G := G) I a).card

abbrev uniques (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  ordinaryUnique (G := G) I (R G I) a

abbrev rowCost (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  crossContacts (G := G) I (R G I) a

abbrev ordinaryCount (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x : Fin 67) :=
  (ordinaryNeighbors (G := G) I x).card

abbrev groupCount (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)

def group (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (p : Nat) : Finset (Fin 67) :=
  I.filter (fun a => privateSize G I a = p)

theorem mem_group {p : Nat} {a : Fin 67} :
    a ∈ group G I p ↔ a ∈ I ∧ privateSize G I a = p := mem_filter

theorem Context.group_card (c : Context G I k) (j : Fin 4) :
    (group G I j.val).card = groupCount G I j := by
  congr 1
  ext a
  rw [mem_group, mem_filter]
  refine and_congr_right fun ha => ?_
  change (privateGroup (G := G) I a).card = j.val ↔ _
  rw [← eleven_anchor_private_size_eq c.no14 c.indep c.size ha]
  exact Fin.val_inj

def BareFree (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x : Fin 67) : Prop :=
  ∀ y ∈ R G I, ¬ Bare G x y

open Classical in
def deficiency (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) : Prop :=
  privateSize G I a = 1 ∧ (uniques G I a).card = 1 ∧ rowCost G I a = 0

instance (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :
    Decidable (deficiency G I a) := by
  unfold deficiency
  infer_instance

open Classical in
def deficient (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) : Finset (Fin 67) :=
  I.filter (deficiency G I)

open Classical in
abbrev crossTotal (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ a ∈ I, rowCost G I a

open Classical in
abbrev uniqueTotal (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ a ∈ I, (uniques G I a).card

open Classical in
abbrev uniqueZero (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ a ∈ group G I 0, (uniques G I a).card

open Classical in
abbrev ordinaryTotal (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ x ∈ R G I, ordinaryCount G I x

theorem Context.possible (c : Context G I k) {x y : Fin 6}
    (h : Bare G (c.v x) (c.v y)) : possibleBare k x y := by
  apply bare_candidates k x y
  refine ⟨(c.adj x y).mp h.1, ?_⟩
  intro z hz
  exact h.2 ⟨c.v z, (c.adj z x).mpr hz.1.symm, (c.adj z y).mpr hz.2.symm⟩

theorem Context.clean (c : Context G I k) (x : Fin 6)
    (h : ∀ y, ¬ possibleBare k x y) : BareFree G I (c.v x) := by
  intro y hy hBare
  obtain ⟨j, rfl⟩ := c.labelOf hy
  exact h j (c.possible hBare)

open Classical in
/-- The bare degree cannot exceed the number of candidates in the atlas. -/
private theorem Context.bare_bound (c : Context G I k) (x : Fin 6) :
    ((R G I).filter (Bare G (c.v x))).card ≤ (univ.filter (possibleBare k x)).card := by
  classical
  have h₁ : (univ.filter (fun j : Fin 6 => Bare G (c.v x) (c.v j))).card =
      ((R G I).filter (Bare G (c.v x))).card :=
    eleven_anchor_residue_filter_card c.e (Bare G (c.v x))
  rw [← h₁]
  exact card_le_card fun _ hj => mem_filter.mpr ⟨mem_univ _, c.possible (mem_filter.mp hj).2⟩

open Classical in
theorem Context.bare_bound_off_center (c : Context G I k) (x : Fin 6)
    (h : k = 0 ∨ x ≠ 5) : ((R G I).filter (Bare G (c.v x))).card ≤ 1 := by
  apply (c.bare_bound x).trans
  fin_cases k
  · exact bare_candidate_neighbors.1 x
  · exact bare_candidate_neighbors.2.1 x (h.resolve_left (by decide))

private theorem Context.unique_pair_clean (c : Context G I k) {a x y : Fin 67} (ha : a ∈ I)
    (hx : x ∈ uniques G I a) (hy : y ∈ uniques G I a) (hne : x ≠ y) :
    BareFree G I x ∨ BareFree G I y := by
  classical
  change (∀ u ∈ R G I, ¬ Bare G x u) ∨ (∀ v ∈ R G I, ¬ Bare G y v)
  by_contra! h
  obtain ⟨u, hu, huBare⟩ := h.1
  obtain ⟨v, hv, hvBare⟩ := h.2
  obtain ⟨X, rfl⟩ := c.labelOf (mem_filter.mp hx).1
  obtain ⟨Y, rfl⟩ := c.labelOf (mem_filter.mp hy).1
  obtain ⟨U, rfl⟩ := c.labelOf hu
  obtain ⟨V, rfl⟩ := c.labelOf hv
  have hXY := (c.adj X Y).mp (two_uniques_adjacent c.localI ha hx hy hne)
  rcases possible_bare_unique_pair k X Y U V hXY (c.possible huBare) (c.possible hvBare) with h | h
  · subst U
    exact huBare.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  · subst V
    exact hvBare.2 ⟨a, (unique_anchor_contact hy).symm, (unique_anchor_contact hx).symm⟩

theorem Context.one_cross_of_clean (c : Context G I k) {a x : Fin 67}
    (ha : a ∈ I) (hp : privateSize G I a = 1) (hx : x ∈ uniques G I a)
    (hClean : BareFree G I x) : 2 ≤ rowCost G I a := by
  classical
  have hZero : ((R G I).filter (Bare G x)).card ≤ 0 := by
    rw [show (R G I).filter (Bare G x) = ∅ from
      eq_empty_iff_forall_notMem.mpr fun y hy => hClean y (mem_filter.mp hy).1 (mem_filter.mp hy).2]
    simp
  simpa using eleven_six_one_unique_cross_of_bare_neighbors c.fourFree c.no14 c.indep
    c.size ha hp c.residueSize hx hZero

open Classical in
theorem Context.deficiency_shape (c : Context G I k) {a : Fin 67} (ha : a ∈ deficient G I) :
    k = 1 ∧ uniques G I a = {c.v 5} ∧ Bare G (c.v 5) (c.v 1) ∧ Bare G (c.v 5) (c.v 2) := by
  obtain ⟨haI, hp, hq, hc⟩ := mem_filter.mp ha
  obtain ⟨x, hx⟩ := card_eq_one.mp hq
  have hxU : x ∈ uniques G I a := by simp [hx]
  obtain ⟨j, rfl⟩ := c.labelOf (mem_filter.mp hxU).1
  have hB := eleven_six_one_unique_cross_of_bare_neighbors c.fourFree c.no14 c.indep
    c.size haI hp c.residueSize hxU (k := ((R G I).filter (Bare G (c.v j))).card) le_rfl
  change 2 ≤ rowCost G I a + ((R G I).filter (Bare G (c.v j))).card at hB
  have hK : k = 1 := by
    fin_cases k
    · have hDeg := c.bare_bound_off_center j (Or.inl rfl)
      omega
    · rfl
  have hj : j = 5 := by
    by_contra hNe
    have hDeg := c.bare_bound_off_center j (Or.inr hNe)
    omega
  subst j
  have hSub : (R G I).filter (Bare G (c.v 5)) ⊆ {c.v 1, c.v 2} := by
    intro y hy
    obtain ⟨hyR, hBare⟩ := mem_filter.mp hy
    obtain ⟨l, rfl⟩ := c.labelOf hyR
    have h := c.possible hBare
    rw [hK] at h
    rcases mem_insert.mp (bare_candidate_neighbors.2.2.1 l h) with h | h
    · subst l; simp
    · obtain rfl := mem_singleton.mp h
      simp
  have hPair : ({c.v 1, c.v 2} : Finset (Fin 67)).card = 2 :=
    card_pair (fun he => (by decide : (1 : Fin 6) ≠ 2) (c.inj he))
  have hEq := eq_of_subset_of_card_le hSub (by omega)
  have hb (j : Fin 6) (hj : c.v j ∈ ({c.v 1, c.v 2} : Finset (Fin 67))) : Bare G (c.v 5) (c.v j) :=
    (mem_filter.mp (hEq.symm ▸ hj)).2
  exact ⟨hK, hx, hb 1 (by simp), hb 2 (by simp)⟩

open Classical in
theorem Context.deficient_card (c : Context G I k) : (deficient G I).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have hA := (c.deficiency_shape ha).2.1
  have hB := (c.deficiency_shape hb).2.1
  have hAN := (mem_filter.mp (show c.v 5 ∈ uniques G I a by simp [hA])).2
  have hBN := (mem_filter.mp (show c.v 5 ∈ uniques G I b by simp [hB])).2
  exact singleton_inj.mp (hAN.symm.trans hBN)

open Classical in
theorem Context.pointwise (c : Context G I k) {a : Fin 67} (ha : a ∈ I) :
    elevenAnchorCrossBase 6 (privateSize G I a) + (uniques G I a).card ≤ rowCost G I a +
      (if privateSize G I a = 0 then (uniques G I a).card else 0) +
      (if deficiency G I a then 1 else 0) := by
  let p := privateSize G I a
  let q := (uniques G I a).card
  let C := rowCost G I a
  have hp : p ≤ 3 := eleven_anchor_private_size_le_three c.no14 c.indep c.size ha
  have hCaps := eleven_anchor_unique_caps c.fourFree c.no14 c.indep c.localI c.size ha
  change p + q ≤ 3 ∧ q ≤ 2 ∧ (p = 2 → q ≤ 1) ∧ (p = 3 → q = 0) at hCaps
  change elevenAnchorCrossBase 6 p + q ≤ C + (if p = 0 then q else 0) +
    (if p = 1 ∧ q = 1 ∧ C = 0 then 1 else 0)
  interval_cases hp' : p
  · simp [elevenAnchorCrossBase]
  · by_cases hq : q ≤ 1
    · by_cases hC : C = 0
      · by_cases hOne : q = 1 <;> simp [elevenAnchorCrossBase, hC, hOne] <;> omega
      · simp [elevenAnchorCrossBase, hC]; omega
    · obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < (uniques G I a).card by
        change 1 < q
        omega)
      have hCost : 2 ≤ C := (c.unique_pair_clean ha hx hy hne).elim
        (c.one_cross_of_clean ha hp' hx) (c.one_cross_of_clean ha hp' hy)
      have hq' := hCaps.2.1
      simp [elevenAnchorCrossBase]
      omega
  · have hq := hCaps.2.2.1 rfl
    by_cases hZ : q = 0
    · have hCost := eleven_anchor_size_two_cross_cost c.fourFree c.no14 c.indep c.size ha hp'
      change (R G I).card - 3 ≤ C at hCost
      rw [c.residueSize] at hCost
      simpa [elevenAnchorCrossBase, hZ] using hCost
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hZ)
      have hCost := eleven_anchor_size_two_unique_cross_cost c.no14 c.indep c.size ha hp' hx
      change (R G I).card - 2 ≤ C at hCost
      rw [c.residueSize] at hCost
      simp [elevenAnchorCrossBase]; omega
  · have hCost := eleven_anchor_size_three_cross_cost c.fourFree c.no14 c.indep c.size ha hp'
    change max (R G I).card (2 * (R G I).card - 6) ≤ C at hCost
    rw [c.residueSize] at hCost
    have hq := hCaps.2.2.2 rfl
    simpa [elevenAnchorCrossBase, hq] using hCost

theorem Context.physical_budget (c : Context G I k) :
    12 ≤ ordinaryTotal G I + uniqueTotal G I ∧ ordinaryTotal G I + crossTotal G I ≤ 60 := by
  classical
  have h := eleven_anchor_physical_degree_and_ordinary_budget c.fourFree c.no14 c.localI
  dsimp only at h
  rw [c.residueSize, c.edgeCount] at h
  have hRaw := h.2.2
  change 18 + ordinaryTotal G I + crossTotal G I ≤ 78 at hRaw
  exact ⟨h.2.1, by omega⟩

open Classical in
theorem Context.ledger (c : Context G I k) :
    3 * groupCount G I 2 + 6 * groupCount G I 3 + uniqueTotal G I ≤
      crossTotal G I + uniqueZero G I + (deficient G I).card := by
  have h := sum_le_sum (s := I) (fun a ha => c.pointwise ha)
  simp only [sum_add_distrib, ← sum_filter] at h
  have hBase := eleven_anchor_sum_private_weights c.no14 c.indep c.size (elevenAnchorCrossBase 6)
  norm_num [elevenAnchorCrossBase] at hBase
  change (∑ a ∈ I, elevenAnchorCrossBase 6 (privateSize G I a)) =
    3 * groupCount G I 2 + 6 * groupCount G I 3 at hBase
  change (∑ a ∈ I, elevenAnchorCrossBase 6 (privateSize G I a)) + uniqueTotal G I ≤
    crossTotal G I + uniqueZero G I + ∑ _a ∈ deficient G I, (1 : Nat) at h
  rw [hBase] at h
  simpa using h

open Classical in
theorem Context.unique_zero_bound (c : Context G I k) :
    uniqueZero G I ≤ 2 * groupCount G I 0 := by
  have h := sum_le_sum (s := group G I 0) (g := fun _ => 2)
    fun _ ha => eleven_anchor_unique_le_two c.fourFree c.localI (mem_group.mp ha).1
  change uniqueZero G I ≤ ∑ _a ∈ group G I 0, (2 : Nat) at h
  have hGroup := c.group_card 0
  change (group G I 0).card = groupCount G I 0 at hGroup
  simpa [sum_const, Nat.mul_comm, hGroup] using h

open Classical in
/-- If the normal budget is exact, a bare-free ordinary unique must have a
second unique at its anchor, or its crossing above the budget is one. -/
theorem Context.clean_unique_has_peer (c : Context G I k) {a x : Fin 67}
    (ha : a ∈ I) (hp : privateSize G I a = 1) (hx : x ∈ uniques G I a)
    (hClean : BareFree G I x)
    (hNoZero : ∀ b ∈ I, privateSize G I b ≠ 0)
    (hBase : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hDef : deficient G I = ∅) :
    ∃ y ∈ uniques G I a, y ≠ x := by
  by_contra! hNoPeer
  have hU : uniques G I a = {x} := by
    ext y
    exact ⟨fun hy => mem_singleton.mpr (hNoPeer y hy), fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
  have hCost := c.one_cross_of_clean ha hp hx hClean
  have hRows (b : Fin 67) (hb : b ∈ I) :
      elevenAnchorCrossBase 6 (privateSize G I b) + (uniques G I b).card +
        (if b = a then 1 else 0) ≤ rowCost G I b := by
    by_cases he : b = a
    · subst b
      simpa [elevenAnchorCrossBase, hp, hU] using hCost
    · have hD : ¬ deficiency G I b := fun h => by
        have hmem : b ∈ deficient G I := mem_filter.mpr ⟨hb, h⟩
        simp [hDef] at hmem
      simpa [he, hNoZero b hb, hD] using c.pointwise hb
  have h := sum_le_sum (s := I) hRows
  simp only [sum_add_distrib, ← sum_filter] at h
  have hSum := eleven_anchor_sum_private_weights c.no14 c.indep c.size (elevenAnchorCrossBase 6)
  rw [show (∑ b ∈ I, elevenAnchorCrossBase 6 (privateSize G I b)) = 48 by
    simpa [elevenAnchorCrossBase, hBase] using hSum] at h
  have hFilter : I.filter (· = a) = {a} := by ext b; simp +contextual [ha]
  rw [hFilter] at h
  simp only [sum_singleton] at h
  change 48 + uniqueTotal G I + 1 ≤ crossTotal G I at h
  obtain ⟨hOrd, hBudget⟩ := c.physical_budget
  omega

end
end Erdos151.Order67.ElevenNineSingle
