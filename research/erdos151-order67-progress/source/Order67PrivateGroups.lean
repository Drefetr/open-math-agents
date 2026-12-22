import Order67Reduction
import Order67ResidualDensity
import Order67OrdinaryEnlargement
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Private groups in safe-set packing

Removing an anchor and adding a private group of size `13 - I.card` leaves room for
two more vertices in a safe fourteen-set. At thirteen independent anchors, every outsider
has an ambient bare contact, and each bare-private group has at most one vertex.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

open Classical in
/-- The degree sum of an independent dominating set, plus its private outsiders,
equals two per outsider plus the excess contacts beyond two. -/
theorem ordinary_private_card_add_degree_sum {I : Finset (Fin n)}
    (hIndependent : G.IsIndepSet I)
    (hDominates : ∀ x ∉ I, ∃ v ∈ I, G.Adj x v) :
    (∑ v ∈ I, G.degree v) +
        ((univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)).card =
      2 * (n - I.card) + ∑ x ∈ univ \ I, ((I.filter (G.Adj x)).card - 2) := by
  classical
  let outsiders := univ \ I
  let contacts (x : Fin n) := (I.filter (G.Adj x)).card
  have hOutsiders : outsiders.card = n - I.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ I)
    simpa [outsiders] using Nat.eq_sub_of_add_eq h
  have hDegree (v : Fin n) (hv : v ∈ I) :
      G.degree v = (outsiders.bipartiteAbove G.Adj v).card := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp only [mem_neighborFinset, mem_bipartiteAbove, outsiders, mem_sdiff, mem_univ, true_and]
    exact ⟨fun hx => ⟨fun hxI => hIndependent hv hxI hx.ne hx, hx⟩, And.right⟩
  have hSum : (∑ v ∈ I, G.degree v) = ∑ x ∈ outsiders, contacts x := by
    calc
      _ = ∑ v ∈ I, (outsiders.bipartiteAbove G.Adj v).card := sum_congr rfl hDegree
      _ = ∑ x ∈ outsiders, (I.bipartiteBelow G.Adj x).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro x _
        congr 1
        ext v
        simp [G.adj_comm x v]
  have hPrivate : (outsiders.filter (fun x => contacts x = 1)).card =
      ∑ x ∈ outsiders, if contacts x = 1 then (1 : ℕ) else 0 := by
    rw [card_eq_sum_ones, sum_filter]
  change (∑ v ∈ I, G.degree v) + (outsiders.filter (fun x => contacts x = 1)).card =
    2 * (n - I.card) + ∑ x ∈ outsiders, (contacts x - 2)
  rw [hSum, hPrivate, ← sum_add_distrib]
  calc
    _ = ∑ x ∈ outsiders, (2 + (contacts x - 2)) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨v, hv, hAdj⟩ := hDominates x (mem_sdiff.mp hx).2
      have hPos : 0 < contacts x := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hAdj⟩⟩
      by_cases hOne : contacts x = 1
      · simp [hOne]
      · rw [if_neg hOne]
        omega
    _ = _ := by
      rw [sum_add_distrib]
      simp [hOutsiders, Nat.mul_comm]

open Classical in
/-- Summing ordinary private fibers counts each one-contact outsider once. -/
theorem sum_card_ordinary_private_fibers {I : Finset (Fin n)} :
    (∑ a ∈ I, (((univ \ I).filter
      (fun x => (I.filter (G.Adj x)).card = 1)).bipartiteAbove
        (OrdinaryPrivateAt G I) a).card) =
    ((univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)).card := by
  classical
  let F := (univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)
  let R (a x : Fin n) := OrdinaryPrivateAt G I a x
  have hOne (x : Fin n) (hx : x ∈ F) : (I.bipartiteBelow R x).card = 1 := by
    have hxout := (mem_sdiff.mp (mem_filter.mp hx).1).2
    obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hx).2
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext v
    simp only [mem_bipartiteBelow, mem_singleton]
    constructor
    · intro ⟨hv, _, hAdj, _⟩
      have hm : v ∈ I.filter (G.Adj x) := mem_filter.mpr ⟨hv, hAdj⟩
      rw [ha] at hm
      exact mem_singleton.mp hm
    · intro hv
      subst v
      have ha' : a ∈ I.filter (G.Adj x) := by rw [ha]; simp
      refine ⟨(mem_filter.mp ha').1, hxout, (mem_filter.mp ha').2, ?_⟩
      intro y hy hne hAdj
      have hm : y ∈ I.filter (G.Adj x) := mem_filter.mpr ⟨hy, hAdj⟩
      rw [ha] at hm
      exact hne (mem_singleton.mp hm)
  change (∑ a ∈ I, (F.bipartiteAbove R a).card) = F.card
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    sum_congr rfl hOne, sum_const, smul_eq_mul, mul_one]

open Classical in
/-- Ordinary locality gives each anchor two private places, with one place at an
anchor whose incident edges are all bare. -/
theorem ordinary_private_budget_of_local {I P : Finset (Fin n)}
    (hK4 : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) (hSubset : P ⊆ I)
    (hPure : ∀ a ∈ P, ∀ x, G.Adj a x → Bare G a x) :
    ((univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)).card +
      P.card ≤ 2 * I.card := by
  classical
  let F := (univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)
  let R (a x : Fin n) := OrdinaryPrivateAt G I a x
  let slot (a : Fin n) := F.bipartiteAbove R a
  have hCount : (∑ a ∈ I, (slot a).card) = F.card := sum_card_ordinary_private_fibers
  have hCap (a : Fin n) (ha : a ∈ I) : (slot a).card ≤ 2 := by
    by_contra! h
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show 3 ≤ (slot a).card by omega)
    have hAdj (x : Fin n) (hx : x ∈ T) : OrdinaryPrivateAt G I a x :=
      ((mem_bipartiteAbove R).mp (hT hx)).2
    have hTriangle : G.IsNClique 3 T := ⟨fun x hx y hy hne =>
      hLocal.2 a ha x y (hAdj x hx) (hAdj y hy) hne, hc⟩
    exact hK4 _ (hTriangle.insert (a := a) (fun x hx => (hAdj x hx).2.1.symm))
  have hPureCap (a : Fin n) (ha : a ∈ I) (haP : a ∈ P) : (slot a).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hx' : OrdinaryPrivateAt G I a x := ((mem_bipartiteAbove R).mp hx).2
    have hy' : OrdinaryPrivateAt G I a y := ((mem_bipartiteAbove R).mp hy).2
    have hxy := hLocal.2 a ha x y hx' hy' hne
    exact (hPure a haP x hx'.2.1.symm).2 ⟨y, hy'.2.1, hxy.symm⟩
  have hSlot (a : Fin n) (ha : a ∈ I) :
      (slot a).card + (if a ∈ P then 1 else 0) ≤ 2 := by
    by_cases haP : a ∈ P
    · have := hPureCap a ha haP
      simp only [haP, if_true]
      omega
    · simpa [haP] using hCap a ha
  have hFilter : I.filter (· ∈ P) = P := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hSubset hx))
  have hIndicator : (∑ a ∈ I, if a ∈ P then (1 : ℕ) else 0) = P.card := by
    rw [← sum_filter, hFilter]
    simp
  have hTotal := sum_le_sum (s := I) hSlot
  rw [sum_add_distrib, hCount, hIndicator] at hTotal
  simpa [F, Nat.mul_comm] using hTotal

open Classical in
/-- A dominating bare eight with a single pure high anchor cannot have both
the triple exclusion in every private fiber and the low-pair exclusion in
the low fibers. The retained-neighborhood arguments supply those exclusions. -/
theorem bare_eight_private_fiber_contradiction {G : SimpleGraph (Fin 67)}
    {I H : Finset (Fin 67)} {p t : Fin 67}
    (hK4 : G.CliqueFree 4) (hI : G.IsIndepSet I) (hCard : I.card = 8)
    (hDominates : ∀ x ∉ I, ∃ a ∈ I, G.Adj x a)
    (hpOut : p ∉ I) (hpAdj : ∀ a ∈ I, G.Adj p a)
    (ht : t ∈ I) (htHigh : t ∈ H) (htDegree : G.degree t ≤ 9)
    (hDegree : ∀ a ∈ I, G.degree a ≤ 13)
    (hPure : ∀ x ∈ H, ∀ y, G.Adj x y → Bare G x y)
    (hNoTriple : ∀ a ∈ I, ∀ X : Finset (Fin 67), X.card = 3 →
      (∀ x ∈ X, OrdinaryPrivateAt G I a x) → ¬ G.IsIndepSet X)
    (hLowClique : ∀ a ∈ I.erase t, ∀ x, x ∉ H → ∀ y, y ∉ H →
      OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y → x ≠ y → G.Adj x y) :
    False := by
  classical
  let F := (univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)
  let slot (a : Fin 67) := F.bipartiteAbove (OrdinaryPrivateAt G I) a
  have hPrivate (a x : Fin 67) (hx : x ∈ slot a) : OrdinaryPrivateAt G I a x :=
    ((mem_bipartiteAbove _).mp hx).2
  have hIndepCap (a : Fin 67) (ha : a ∈ I) (X : Finset (Fin 67))
      (hX : X ⊆ slot a) (hIndep : G.IsIndepSet X) : X.card ≤ 2 := by
    by_contra! h
    obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
    exact hNoTriple a ha Y hY (fun x hx => hPrivate a x (hX (hYX hx)))
      (fun x hx y hy => hIndep (hYX hx) (hYX hy))
  have hHighCap : (slot t).card ≤ 2 := by
    apply hIndepCap t ht _ Subset.rfl
    intro x hx y hy _ hxy
    have htx := (hPrivate t x hx).2.1
    have hty := (hPrivate t y hy).2.1
    exact (hPure t htHigh x htx.symm).2 ⟨y, hty, hxy.symm⟩
  have hLowCap (a : Fin 67) (ha : a ∈ I.erase t) : (slot a).card ≤ 3 := by
    let L := (slot a).filter (· ∉ H)
    let K := (slot a).filter (· ∈ H)
    have hL : L.card ≤ 2 := by
      by_contra! h
      obtain ⟨Y, hYL, hY⟩ := exists_subset_card_eq (show 3 ≤ L.card by omega)
      have hTri : G.IsNClique 3 Y := ⟨by
        intro x hx y hy hxy
        obtain ⟨hxS, hxH⟩ := mem_filter.mp (hYL hx)
        obtain ⟨hyS, hyH⟩ := mem_filter.mp (hYL hy)
        exact hLowClique a ha x hxH y hyH (hPrivate a x hxS) (hPrivate a y hyS) hxy, hY⟩
      exact hK4 _ (hTri.insert (a := a) (fun x hx =>
        (hPrivate a x (mem_filter.mp (hYL hx)).1).2.1.symm))
    by_cases hK : K.card ≤ 1
    · have hSplit : L.card + K.card = (slot a).card := by
        simpa [L, K, Nat.add_comm] using
          (card_filter_add_card_filter_not (s := slot a) (p := fun x => x ∈ H))
      omega
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < K.card by omega)
      have hIso (v w : Fin 67) (hv : v ∈ K) (hw : w ∈ slot a) : ¬ G.Adj v w := by
        intro hadj
        obtain ⟨hvS, hvH⟩ := mem_filter.mp hv
        exact (hPure v hvH a (hPrivate a v hvS).2.1).2
          ⟨w, hadj.symm, (hPrivate a w hw).2.1⟩
      have hxS : x ∈ slot a := (mem_filter.mp hx).1
      have hyS : y ∈ slot a := (mem_filter.mp hy).1
      have hSub : slot a ⊆ {x, y} := by
        intro z hz
        by_contra hNot
        have hzx : z ≠ x := fun h => hNot (by simp [h])
        have hzy : z ≠ y := fun h => hNot (by simp [h])
        have hxy' := hIso x y hx hyS
        have hxz' := hIso x z hx hz
        have hyz' := hIso y z hy hz
        have hIndep : G.IsIndepSet ({x, y, z} : Finset (Fin 67)) := by
          intro u hu v hv hne hadj
          simp only [mem_coe, mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first
            | exact hne rfl
            | exact hxy' hadj
            | exact hxy' hadj.symm
            | exact hxz' hadj
            | exact hxz' hadj.symm
            | exact hyz' hadj
            | exact hyz' hadj.symm
        have hCap := hIndepCap a (mem_of_mem_erase ha) _ (by
          simp [insert_subset_iff, hxS, hyS, hz]) hIndep
        simp [hxy, hzx.symm, hzy.symm] at hCap
      exact (card_le_card hSub).trans card_le_two |>.trans (by decide)
  have hCount : (∑ a ∈ I, (slot a).card) = F.card := sum_card_ordinary_private_fibers
  have hHolders := sum_le_sum (s := I.erase t) hLowCap
  rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hCard] at hHolders
  have hHolderSplit := sum_erase_add I (fun a => (slot a).card) ht
  rw [hCount] at hHolderSplit
  have hDegrees := sum_le_sum (s := I.erase t)
    (fun a ha => hDegree a (mem_of_mem_erase ha))
  rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hCard] at hDegrees
  have hDegreeSplit := sum_erase_add I (fun a => G.degree a) ht
  have hCenter : I.filter (G.Adj p) = I := filter_eq_self.mpr hpAdj
  have hExcess : 6 ≤ ∑ x ∈ univ \ I, ((I.filter (G.Adj x)).card - 2) := by
    have h := single_le_sum (f := fun x => (I.filter (G.Adj x)).card - 2)
      (fun x (_ : x ∈ univ \ I) => Nat.zero_le _) (a := p) (by simp [hpOut])
    simpa [hCenter, hCard] using h
  have hLower := ordinary_private_card_add_degree_sum hI hDominates
  change (∑ a ∈ I, G.degree a) + F.card =
    2 * (67 - I.card) + ∑ x ∈ univ \ I, ((I.filter (G.Adj x)).card - 2) at hLower
  rw [hCard] at hLower
  omega

open Classical in
/-- An ordinary private-count bound forces low contacts at the selected highs. The
marked high is omitted, and `retained` counts its contacts to selected lows. -/
theorem ordinary_low_contacts_lower_bound {I H : Finset (Fin n)} {mark : Fin n}
    {privatePenalty retained : ℕ}
    (hIndependent : G.IsIndepSet I)
    (hDominates : ∀ x ∉ I, ∃ v ∈ I, G.Adj x v)
    (hLowDegree : ∀ v ∈ I \ H, G.degree v ≤ 13)
    (hMarkHigh : mark ∈ H) (hMarkOutside : mark ∉ I)
    (hRetained : retained ≤ ((I \ H).filter (G.Adj mark)).card)
    (hPrivate : ((univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)).card +
      privatePenalty ≤ 2 * I.card) :
    2 * n + 15 * (I ∩ H).card + privatePenalty + retained ≤
      (∑ v ∈ I ∩ H, ((univ \ H).filter (G.Adj v)).card) +
        17 * I.card + 2 * H.card := by
  classical
  let L := I \ H
  let S := I ∩ H
  let Y := H \ I
  let O := univ \ I
  let contact (A : Finset (Fin n)) (v : Fin n) := (A.filter (G.Adj v)).card
  let excess (v : Fin n) := contact I v - 2
  have hLS : Disjoint L S := disjoint_left.mpr (fun _ hxL hxS =>
    (mem_sdiff.mp hxL).2 (mem_inter.mp hxS).2)
  have hUnion : L ∪ S = I := by
    ext v
    simp only [L, S, mem_union, mem_sdiff, mem_inter]
    tauto
  have hSum := sum_union (f := fun v => G.degree v) hLS
  rw [hUnion] at hSum
  have hSize := card_union_of_disjoint hLS
  rw [hUnion] at hSize
  have hHighSize : Y.card + S.card = H.card := by
    simpa [Y, S, inter_comm] using card_sdiff_add_card_inter H I
  have hAt (v : Fin n) (hv : v ∈ S) :
      G.degree v = contact (univ \ H) v + (Y.bipartiteAbove G.Adj v).card := by
    rw [← G.card_neighborFinset_eq_degree]
    let B := G.neighborFinset v
    have hHigh : (B.filter fun w => w ∈ H) = Y.bipartiteAbove G.Adj v := by
      ext w
      simp only [B, Y, mem_filter, mem_neighborFinset, mem_bipartiteAbove, mem_sdiff]
      exact ⟨fun ⟨hvw, hwH⟩ =>
          ⟨⟨hwH, fun hwI => hIndependent (mem_inter.mp hv).1 hwI hvw.ne hvw⟩, hvw⟩,
        fun ⟨hw, hvw⟩ => ⟨hvw, hw.1⟩⟩
    have hLow : (B.filter fun w => w ∉ H) = (univ \ H).filter (G.Adj v) := by
      ext w
      simp [B, and_comm]
    have hPart := card_filter_add_card_filter_not (s := B) (fun w => w ∈ H)
    rw [hHigh, hLow] at hPart
    simpa [B, contact, Nat.add_comm] using hPart.symm
  have hCut : (∑ v ∈ S, G.degree v) =
      (∑ v ∈ S, contact (univ \ H) v) + ∑ y ∈ Y, contact S y := by
    rw [sum_congr rfl hAt, sum_add_distrib, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    congr 1
    apply sum_congr rfl
    intro y _
    congr 1
    ext v
    simp [G.adj_comm v y]
  have hMarkY : mark ∈ Y := mem_sdiff.mpr ⟨hMarkHigh, hMarkOutside⟩
  have hContacts : contact L mark + contact S mark = contact I mark := by
    have hFiltered := hLS.mono (filter_subset (G.Adj mark) L) (filter_subset (G.Adj mark) S)
    dsimp [contact]
    rw [← card_union_of_disjoint hFiltered, ← filter_union, hUnion]
  have hBound (y : Fin n) : contact S y + (if y = mark then retained else 0) ≤
      2 + excess y := by
    by_cases hEq : y = mark
    · subst y
      simp only [if_true, excess]
      change retained ≤ contact L mark at hRetained
      omega
    · have hSubset : S ⊆ I := inter_subset_left
      have hLe : contact S y ≤ contact I y := card_le_card (filter_subset_filter _ hSubset)
      simp only [hEq, if_false, add_zero, excess]
      omega
  have hCross := sum_le_sum (s := Y) (fun y _ => hBound y)
  rw [sum_add_distrib, sum_add_distrib] at hCross
  have hIndicator : (∑ y ∈ Y, if y = mark then retained else 0) = retained := by
    simp [hMarkY]
  have hTwo : (∑ _y ∈ Y, (2 : ℕ)) = 2 * Y.card := by
    simp [Nat.mul_comm]
  rw [hIndicator, hTwo] at hCross
  have hSubset : Y ⊆ O := fun y hy => mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩
  have hExcess : (∑ y ∈ Y, excess y) ≤ ∑ y ∈ O, excess y :=
    sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => Nat.zero_le _)
  have hLow := sum_le_sum (s := L) hLowDegree
  have hLowConstant : (∑ _v ∈ L, (13 : ℕ)) = 13 * L.card := by
    simp [Nat.mul_comm]
  rw [hLowConstant] at hLow
  have hOrdinary := ordinary_private_card_add_degree_sum hIndependent hDominates
  change (∑ v ∈ I, G.degree v) + (O.filter (fun x => contact I x = 1)).card =
    2 * (n - I.card) + ∑ x ∈ O, excess x at hOrdinary
  change (O.filter (fun x => contact I x = 1)).card + privatePenalty ≤
    2 * I.card at hPrivate
  rw [hSum, hCut] at hOrdinary
  change 2 * n + 15 * S.card + privatePenalty + retained ≤
    (∑ v ∈ S, contact (univ \ H) v) + 17 * I.card + 2 * H.card
  have hCard : I.card ≤ n := by simpa using card_le_card (subset_univ I)
  omega

private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

/-- Add a vertex if it introduces neither a bare edge nor a triangle. -/
theorem safe_insert {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B, ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) :
    Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact G.irrefl hab
    · exact G.irrefl hab
    · exact G.irrefl hac
    · exact htriangle b hbB c hcB ⟨hab, hac, hbc⟩
    · exact G.irrefl hbc
    · exact htriangle a haB c hcB ⟨hab.symm, hbc, hac⟩
    · exact htriangle a haB b hbB ⟨hac.symm, hbc.symm, hab⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · exact hbare a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

/-- Two independent sets have a safe union if their cross edges are nonbare. -/
theorem safe_union_of_independent {A P : Finset (Fin n)}
    (hA : G.IsIndepSet (A : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hbare : ∀ u ∈ A, ∀ p ∈ P, ¬ Bare G u p) : Safe G (A ∪ P) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc <;>
      first
      | exact hA ha hb hab.ne hab
      | exact hA ha hc hac.ne hac
      | exact hA hb hc hbc.ne hbc
      | exact hP ha hb hab.ne hab
      | exact hP ha hc hac.ne hac
      | exact hP hb hc hbc.ne hbc
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hA ha hb hab.1.ne hab.1
    · exact hbare a ha b hb hab
    · exact hbare b hb a ha (bare_symm hab)
    · exact hP ha hb hab.1.ne hab.1

/-- Two bare-compatible outsiders with no common retained anchor can join
a near-saturated private group after deleting its anchor. -/
theorem near_saturated_pair_absurd {I P : Finset (Fin n)} {i x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hxout : x ∉ I ∪ P) (hyout : y ∉ I ∪ P) (hne : x ≠ y)
    (hxP : ∀ p ∈ P, ¬ G.Adj x p) (hyP : ∀ p ∈ P, ¬ G.Adj y p)
    (hxI : ∀ j ∈ I.erase i, ¬ Bare G x j) (hyI : ∀ j ∈ I.erase i, ¬ Bare G y j)
    (hxy : ¬ Bare G x y)
    (hguard : G.Adj x y → ∀ j ∈ I.erase i, ¬ (G.Adj x j ∧ G.Adj y j)) : False := by
  let B := I.erase i ∪ P
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have hbare {v : Fin n} (hvI : ∀ j ∈ I.erase i, ¬ Bare G v j)
      (hvP : ∀ p ∈ P, ¬ G.Adj v p) : ∀ z ∈ B, ¬ Bare G v z := by
    intro z hz hbz
    rcases mem_union.mp hz with hz | hz
    · exact hvI z hz hbz
    · exact hvP z hz hbz.1
  have hanchor {v z : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p)
      (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ I.erase i :=
    (mem_union.mp hz).resolve_right (fun hzP => hvP z hzP hadj)
  have htriangle {v : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p) :
      ∀ a ∈ B, ∀ b ∈ B, ¬ (G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) := by
    rintro a ha b hb ⟨hva, hvb, hab⟩
    exact hA (hanchor hvP ha hva) (hanchor hvP hb hvb) hab.ne hab
  have hsafe : Safe G (insert x (insert y B)) := by
    apply safe_insert (safe_insert hB (hbare hyI hyP) (htriangle hyP))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hbare hxI hxP z hz
    · rintro a ha b hb ⟨hxa, hxb, hab⟩
      rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
      · exact G.irrefl hab
      · exact hguard hxa b (hanchor hxP hbB hxb) ⟨hxb, hab⟩
      · exact hguard hxb a (hanchor hxP haB hxa) ⟨hxa, hab.symm⟩
      · exact htriangle hxP a haB b hbB ⟨hxa, hxb, hab⟩
  have hsub : B ⊆ I ∪ P := union_subset_union_left (erase_subset i I)
  have hxB : x ∉ B := fun hx => hxout (hsub hx)
  have hyB : y ∉ B := fun hy => hyout (hsub hy)
  have hxnew : x ∉ insert y B := by simp [hne, hxB]
  have hlen := hNo14 _ hsafe
  have hBsize : B.card = I.card - 1 + P.card := by
    dsimp [B]
    rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi]
  rw [card_insert_of_notMem hxnew, card_insert_of_notMem hyB, hBsize] at hlen
  omega

/-- In the compatible residue, consider vertices anticomplete to a near-saturated private
group. If one of them misses every retained anchor, there are at most two such vertices. -/
theorem near_saturated_untouched_card_le_two {I P T : Finset (Fin n)} {i x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hTout : Disjoint T (I ∪ P)) (hTP : ∀ u ∈ T, ∀ p ∈ P, ¬ G.Adj u p)
    (hTI : ∀ u ∈ T, ∀ j ∈ I.erase i, ¬ Bare G u j)
    (hx : x ∈ T) (hxmiss : ∀ j ∈ I.erase i, ¬ G.Adj x j) : T.card ≤ 2 := by
  have hout {u} (hu : u ∈ T) : u ∉ I ∪ P := disjoint_left.mp hTout hu
  have hclique : G.IsClique (T : Set (Fin n)) := by
    intro u hu v hv hne
    by_contra huv
    exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
      (hout hu) (hout hv) hne (hTP u hu) (hTP v hv) (hTI u hu) (hTI v hv)
      (fun hb => huv hb.1) (fun hadj => (huv hadj).elim)
  by_contra! hlarge
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (T.erase x).card by
    rw [card_erase_of_mem hx]
    omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((T.erase x).erase y).card by
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
    omega)
  have hyT := mem_of_mem_erase hy
  have hzT := mem_of_mem_erase (mem_of_mem_erase hz)
  have hxy := (mem_erase.mp hy).1.symm
  have hzx := (mem_erase.mp (mem_of_mem_erase hz)).1
  have hzy := (mem_erase.mp hz).1
  have hnotBare : ¬ Bare G x y := fun hb => hb.2 ⟨z, hclique hzT hx hzx, hclique hzT hyT hzy⟩
  exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
    (hout hx) (hout hyT) hxy (hTP x hx) (hTP y hyT) (hTI x hx) (hTI y hyT)
    hnotBare (fun _ j hj h => hxmiss j hj h.1)

/-- A near-saturated group admits at most one ordinarily unique residual vertex. If a pair
has an edge, the deleted anchor witnesses that it is nonbare. -/
theorem near_saturated_unique_card_le_one {I P U : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hspoke : ∀ p ∈ P, Bare G i p) (hUout : Disjoint U (I ∪ P))
    (hunique : ∀ u ∈ U, G.Adj i u ∧ ∀ j ∈ I.erase i, ¬ G.Adj u j) : U.card ≤ 1 := by
  by_contra! hlarge
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hlarge
  have hmiss {u} (hu : u ∈ U) : ∀ p ∈ P, ¬ G.Adj u p := by
    intro p hp hadj
    exact (hspoke p hp).2 ⟨u, (hunique u hu).1.symm, hadj⟩
  have hnotBare : ¬ Bare G x y := fun hb => hb.2 ⟨i, (hunique x hx).1, (hunique y hy).1⟩
  have hnonbare {u} (hu : u ∈ U) : ∀ j ∈ I.erase i, ¬ Bare G u j :=
    fun j hj hb => (hunique u hu).2 j hj hb.1
  exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
    (disjoint_left.mp hUout hx) (disjoint_left.mp hUout hy) hne
    (hmiss hx) (hmiss hy) (hnonbare hx) (hnonbare hy) hnotBare
      (fun _ j hj h => (hunique x hx).2 j hj h.1)

/-- Every outsider with no bare anchor contact meets each saturated
bare-private group by an ordinary edge. -/
theorem saturated_private_residual_meets {I P : Finset (Fin n)} {i x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hSize : P.card + I.card = 14) (hIP : Disjoint I P)
    (hI : G.IsIndepSet I) (hP : G.IsIndepSet P)
    (hPrivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hx : x ∉ I ∪ P) (hBare : ∀ j ∈ I, ¬ Bare G x j) :
    ∃ p ∈ P, G.Adj x p := by
  by_contra! hMiss
  let A := I.erase i
  have hA : G.IsIndepSet A := hI.mono (Finset.coe_subset.mpr (erase_subset i I))
  have hSafe : Safe G (A ∪ P) := safe_union_of_independent hA hP hPrivate
  have hOutside : x ∉ A ∪ P := fun h => hx (union_subset_union_left (erase_subset i I) h)
  have hAdjacent {z : Fin n} (hz : z ∈ A ∪ P) (h : G.Adj x z) : z ∈ A :=
    (mem_union.mp hz).resolve_right (fun hp => hMiss z hp h)
  have hNew : Safe G (insert x (A ∪ P)) := by
    apply safe_insert hSafe
    · intro z hz h
      exact hBare z (mem_of_mem_erase (hAdjacent hz h.1)) h
    · rintro z hz w hw ⟨hxz, hxw, hzw⟩
      exact hA (hAdjacent hz hxz) (hAdjacent hw hxw) hzw.ne hzw
  have hBound := hNo14 _ hNew
  have hCards : (A ∪ P).card = I.card - 1 + P.card := by
    dsimp [A]
    rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi]
  rw [card_insert_of_notMem hOutside, hCards] at hBound
  have := card_pos.mpr ⟨i, hi⟩
  omega

/-- Every ordinary independent set is safe. -/
theorem safe_of_independent {S : Finset (Fin n)}
    (hS : G.IsIndepSet (S : Set (Fin n))) : Safe G S := by
  constructor
  · rintro a ha b hb _ _ ⟨hab, _, _⟩
    exact hS ha hb hab.ne hab
  · intro a ha b hb hab
    exact hS ha hb hab.1.ne hab.1

/-- Every outsider of an independent thirteen-set has an ambient bare edge to an anchor. -/
theorem bare_contact_of_independent_thirteen {I : Finset (Fin n)} {x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 13) (hx : x ∉ I) :
    ∃ i ∈ I, Bare G i x := by
  by_contra! hmiss
  have hsafe : Safe G (insert x I) :=
    safe_insert (safe_of_independent hI)
      (fun i hi hxi => hmiss i hi (bare_symm hxi))
      (fun a ha b hb ht => hI ha hb ht.2.2.ne ht.2.2)
  have hbound := hNo14 _ hsafe
  rw [card_insert_of_notMem hx, hcard] at hbound
  omega

/-- Outsiders with the same sole ambient bare contact can replace that anchor. -/
theorem bare_private_card_le {I P : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hi : i ∈ I)
    (hIP : Disjoint I P)
    (hprivate : ∀ p ∈ P, Bare G i p ∧ ∀ j ∈ I.erase i, ¬ Bare G j p) :
    P.card ≤ 14 - I.card := by
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hP : G.IsIndepSet (P : Set (Fin n)) := by
    intro p hp q hq _ hpq
    exact (hprivate p hp).1.2 ⟨q, (hprivate q hq).1.1.symm, hpq.symm⟩
  have hsafe : Safe G (I.erase i ∪ P) :=
    safe_union_of_independent hA hP (fun j hj p hp => (hprivate p hp).2 j hj)
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi] at hbound
  omega

/-- A set of outsiders whose sole ambient bare contact in an independent thirteen-set
is the same anchor has at most one member. -/
theorem bare_private_card_le_one_of_independent_thirteen {I P : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 13) (hi : i ∈ I)
    (hIP : Disjoint I P)
    (hprivate : ∀ p ∈ P, Bare G i p ∧ ∀ j ∈ I.erase i, ¬ Bare G j p) : P.card ≤ 1 := by
  simpa [hcard] using bare_private_card_le hNo14 hI hi hIP hprivate

/-- Sum the bare-private capacity over the allowed anchors of an independent set. -/
theorem bare_private_card_le_anchor_subset {I A F : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hAI : A ⊆ I)
    (hIF : Disjoint I F)
    (hcontact : ∀ x ∈ F, ∃ a ∈ A, Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x) :
    F.card ≤ (14 - I.card) * A.card := by
  classical
  let privateAt (a x : Fin n) := Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x
  have hLower (x : Fin n) (hx : x ∈ F) : 1 ≤ (A.bipartiteBelow privateAt x).card := by
    obtain ⟨a, ha, hax⟩ := hcontact x hx
    refine card_pos.mpr ⟨a, ?_⟩
    simp only [mem_bipartiteBelow]
    exact ⟨ha, hax⟩
  have hUpper (a : Fin n) (ha : a ∈ A) :
      (F.bipartiteAbove privateAt a).card ≤ 14 - I.card := by
    have hSub : F.bipartiteAbove privateAt a ⊆ F := by
      intro x hx
      simp only [mem_bipartiteAbove] at hx
      exact hx.1
    apply bare_private_card_le hNo14 hI (hAI ha) (hIF.mono_right hSub)
    intro x hx
    simp only [mem_bipartiteAbove, privateAt] at hx
    exact hx.2
  calc
    F.card = ∑ x ∈ F, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ F, (A.bipartiteBelow privateAt x).card := sum_le_sum hLower
    _ = ∑ a ∈ A, (F.bipartiteAbove privateAt a).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow privateAt).symm
    _ ≤ ∑ a ∈ A, (14 - I.card) := sum_le_sum hUpper
    _ = (14 - I.card) * A.card := by simp [Nat.mul_comm]

/-- Outsiders whose sole ambient bare contacts lie in a subset of an independent
thirteen-set are no more numerous than that subset. -/
theorem bare_private_card_le_anchor_subset_of_independent_thirteen {I A F : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 13) (hAI : A ⊆ I)
    (hIF : Disjoint I F)
    (hcontact : ∀ x ∈ F, ∃ a ∈ A, Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x) :
    F.card ≤ A.card := by
  simpa [hcard] using bare_private_card_le_anchor_subset hNo14 hI hAI hIF hcontact

/-- At most eight outsiders can avoid every bare contact to an independent eleven-set. -/
theorem bare_residual_card_le_eight_of_independent_eleven {I R : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 11) (hIR : Disjoint I R)
    (hbare : ∀ i ∈ I, ∀ r ∈ R, ¬ Bare G i r) : R.card ≤ 8 := by
  classical
  apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG)
  intro S hSR hS
  have hSub : S ⊆ R := by simpa only [Finset.coe_subset] using hSR
  have hInd : G.IsIndepSet (S : Set (Fin n)) := by simpa only [isClique_compl] using hS.1
  have hsafe := safe_union_of_independent hI hInd (fun i hi x hx => hbare i hi x (hSub hx))
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIR.mono_right hSub), hcard, hS.2] at hbound
  omega

/-- An anchor with a reserved bare neighbor outside the covered set has one
fewer bare contact available to cover that set. -/
theorem card_bare_touched_add_reserved_le {L C A H : Finset (Fin n)}
    (hAL : A ⊆ L) (hCH : Disjoint C H) (hLow : ∀ a ∈ L, bareDegree G a ≤ 5)
    (hReserve : ∀ a ∈ A, ∃ v ∈ H, Bare G a v)
    (hTouch : ∀ x ∈ C, ∃ a ∈ L, Bare G a x) :
    C.card + A.card ≤ 5 * L.card := by
  classical
  have hCUpper (a : Fin n) (ha : a ∈ L) :
      (C.bipartiteAbove (Bare G) a).card + (if a ∈ A then 1 else 0) ≤ 5 := by
    let fiber := C.bipartiteAbove (Bare G) a
    have hFiber : fiber ⊆ univ.filter (Bare G a) := fun x hx =>
      mem_filter.mpr ⟨mem_univ _, ((mem_bipartiteAbove (Bare G)).mp hx).2⟩
    have haDegree : (univ.filter (Bare G a)).card ≤ 5 := by simpa only [bareDegree] using hLow a ha
    by_cases haA : a ∈ A
    · obtain ⟨v, hv, hav⟩ := hReserve a haA
      have hvOutside : v ∉ fiber := fun h =>
        Finset.disjoint_left.mp hCH ((mem_bipartiteAbove (Bare G)).mp h).1 hv
      have hSub : insert v fiber ⊆ univ.filter (Bare G a) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, hav⟩
        · exact hFiber hx
      have hCount := (card_le_card hSub).trans haDegree
      rw [if_pos haA]
      rwa [card_insert_of_notMem hvOutside] at hCount
    · rw [if_neg haA, add_zero]
      exact (card_le_card hFiber).trans haDegree
  have hCLower (x : Fin n) (hx : x ∈ C) : 1 ≤ (L.bipartiteBelow (Bare G) x).card := by
    obtain ⟨a, ha, hax⟩ := hTouch x hx
    exact card_pos.mpr ⟨a, by simp only [mem_bipartiteBelow]; exact ⟨ha, hax⟩⟩
  have hSumA : (∑ a ∈ L, if a ∈ A then (1 : ℕ) else 0) = A.card := by
    rw [← sum_filter]
    have hFilter : L.filter (· ∈ A) = A := by
      ext a
      exact mem_filter.trans ⟨And.right, fun ha => ⟨hAL ha, ha⟩⟩
    rw [hFilter]
    simp
  have hCount : C.card ≤ ∑ a ∈ L, (C.bipartiteAbove (Bare G) a).card := by
    calc
      _ = ∑ x ∈ C, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ C, (L.bipartiteBelow (Bare G) x).card := sum_le_sum hCLower
      _ = _ := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Bare G)).symm
  calc
    _ ≤ (∑ a ∈ L, (C.bipartiteAbove (Bare G) a).card) + A.card := Nat.add_le_add_right hCount _
    _ = ∑ a ∈ L, ((C.bipartiteAbove (Bare G) a).card + (if a ∈ A then 1 else 0)) := by
      rw [sum_add_distrib, hSumA]
    _ ≤ ∑ a ∈ L, (5 : ℕ) := sum_le_sum hCUpper
    _ = _ := by simp [Nat.mul_comm]

private theorem card_bare_touched_le_four_per_anchor {L C : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ C) (hLow : ∀ a ∈ L, bareDegree G a ≤ 5)
    (hMark : ∀ a ∈ L, Bare G v a) (hTouch : ∀ x ∈ C, ∃ a ∈ L, Bare G a x) :
    C.card ≤ 4 * L.card := by
  classical
  have hDisjoint : Disjoint C ({v} : Finset (Fin n)) := by simpa using hv
  have hCount := card_bare_touched_add_reserved_le (A := L) (Subset.rfl)
    hDisjoint hLow (fun a ha => ⟨v, mem_singleton_self v, bare_symm (hMark a ha)⟩) hTouch
  omega

/-- Count lows with one bare high neighbor in `U` against an independent eleven-set.
Every low anchor reserves one of its five bare incidences for the marked high. -/
theorem exclusive_bare_low_card_le_of_independent_eleven {I H U F : Finset (Fin n)}
    {v : Fin n} (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 11)
    (hv : v ∈ H) (hFH : Disjoint F H)
    (hLow : ∀ a ∈ I \ H, bareDegree G a ≤ 5) (hMark : ∀ a ∈ I \ H, Bare G v a)
    (hExclusive : ∀ x ∈ F, ∃ u ∈ U, Bare G u x ∧ ∀ y ∈ H, y ≠ u → ¬ Bare G y x) :
    F.card ≤ 5 * (I \ H).card + 8 + 3 * (I ∩ U).card := by
  classical
  let L := I \ H
  let O := F \ I
  let C := O.filter fun x => ∃ a ∈ L, Bare G a x
  let R := (O \ C).filter fun x => ∀ a ∈ I, ¬ Bare G a x
  let P := (O \ C) \ R
  have hCO : C ⊆ O := filter_subset _ _
  have hRMiss : R ⊆ O \ C := filter_subset _ _
  have hDisj : Disjoint I O := Finset.disjoint_left.mpr (fun _ hio hoo => (mem_sdiff.mp hoo).2 hio)
  have hMissLow {x : Fin n} (hx : x ∈ O \ C) (a : Fin n) (ha : a ∈ L) : ¬ Bare G a x := by
    intro hax
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, ⟨a, ha, hax⟩⟩)
  have hvNotC : v ∉ C := fun hvC =>
    Finset.disjoint_left.mp hFH (mem_sdiff.mp (hCO hvC)).1 hv
  have hCountC : C.card ≤ 4 * L.card :=
    card_bare_touched_le_four_per_anchor hvNotC hLow hMark
      (fun _ hx => (mem_filter.mp hx).2)
  have hCountR : R.card ≤ 8 :=
    bare_residual_card_le_eight_of_independent_eleven hG hNo14 hI hcard
      (hDisj.mono_right (hRMiss.trans sdiff_subset)) (fun a ha x hx => (mem_filter.mp hx).2 a ha)
  have hCountP : P.card ≤ 3 * (I ∩ U).card := by
    have hPO : P ⊆ O := (sdiff_subset : P ⊆ O \ C).trans sdiff_subset
    have hContacts (x : Fin n) (hx : x ∈ P) :
        ∃ u ∈ I ∩ U, Bare G u x ∧ ∀ a ∈ I.erase u, ¬ Bare G a x := by
      obtain ⟨u, hu, hux, hunique⟩ := hExclusive x (mem_sdiff.mp (hPO hx)).1
      have hxMiss := mem_sdiff.mp hx
      have hNoOther (a : Fin n) (ha : a ∈ I) (hne : a ≠ u) : ¬ Bare G a x := by
        by_cases haH : a ∈ H
        · exact hunique a haH hne
        · exact hMissLow hxMiss.1 a (mem_sdiff.mpr ⟨ha, haH⟩)
      have huI : u ∈ I := by
        by_contra huOut
        apply hxMiss.2
        exact mem_filter.mpr ⟨hxMiss.1, fun a ha => hNoOther a ha (fun h => huOut (h ▸ ha))⟩
      exact ⟨u, mem_inter.mpr ⟨huI, hu⟩, hux,
        fun a ha => hNoOther a (mem_of_mem_erase ha) (ne_of_mem_erase ha)⟩
    simpa [hcard] using bare_private_card_le_anchor_subset hNo14 hI
      (inter_subset_left : I ∩ U ⊆ I) (hDisj.mono_right hPO) hContacts
  have hInside : (F ∩ I).card ≤ L.card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxF, hxI⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hxI, fun hxH => Finset.disjoint_left.mp hFH hxF hxH⟩
  have hCountF : O.card + (F ∩ I).card = F.card := by
    have hEq : F \ (F ∩ I) = O := by
      ext x
      simp only [O, mem_sdiff, mem_inter]
      tauto
    rw [← hEq]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have hCountO := card_sdiff_add_card_eq_card hCO
  have hCountMiss := card_sdiff_add_card_eq_card hRMiss
  change P.card + R.card = (O \ C).card at hCountMiss
  change F.card ≤ 5 * L.card + 8 + 3 * (I ∩ U).card
  omega

/-- At thirteen anchors, exclusive lows of highs other than the mark either use
a low-to-low contact or are the sole bare-private vertex at their high anchor. -/
theorem marked_exclusive_lows_le_of_independent_thirteen {I H U F : Finset (Fin n)}
    {v : Fin n} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 13)
    (hv : v ∈ H) (hvU : v ∉ U) (hFH : Disjoint F H)
    (hLow : ∀ a ∈ I \ H, bareDegree G a ≤ 5) (hMark : ∀ a ∈ I \ H, Bare G v a)
    (hExclusive : ∀ x ∈ F, ∃ u ∈ U, Bare G u x ∧ ∀ y ∈ H, y ≠ u → ¬ Bare G y x) :
    F.card ≤ 4 * (I \ H).card + (I ∩ U).card := by
  classical
  let L := I \ H
  let C := F.filter fun x => ∃ a ∈ L, Bare G a x
  let P := F \ C
  have hDisj : Disjoint I F := Finset.disjoint_left.mpr (by
    intro x hxI hxF
    obtain ⟨u, huU, _, hunique⟩ := hExclusive x hxF
    have hxL : x ∈ L := mem_sdiff.mpr ⟨hxI, fun hxH => Finset.disjoint_left.mp hFH hxF hxH⟩
    have hvne : v ≠ u := fun heq => hvU (heq.symm ▸ huU)
    exact hunique v hv hvne (hMark x hxL))
  have hvNotC : v ∉ C := fun h => Finset.disjoint_left.mp hFH (mem_filter.mp h).1 hv
  have hTouched : C.card ≤ 4 * L.card :=
    card_bare_touched_le_four_per_anchor hvNotC hLow hMark
      (fun _ hx => (mem_filter.mp hx).2)
  have hPrivate : P.card ≤ (I ∩ U).card := by
    apply bare_private_card_le_anchor_subset_of_independent_thirteen hNo14 hI hcard
      inter_subset_left (hDisj.mono_right sdiff_subset)
    intro x hx
    obtain ⟨hxF, hxNotC⟩ := mem_sdiff.mp hx
    obtain ⟨u, huU, hux, hunique⟩ := hExclusive x hxF
    have hNoOther (a : Fin n) (ha : a ∈ I) (hne : a ≠ u) : ¬ Bare G a x := by
      by_cases haH : a ∈ H
      · exact hunique a haH hne
      · intro hax
        exact hxNotC (mem_filter.mpr ⟨hxF, a, mem_sdiff.mpr ⟨ha, haH⟩, hax⟩)
    have hxOut : x ∉ I := fun hxI => Finset.disjoint_left.mp hDisj hxI hxF
    obtain ⟨a, ha, hax⟩ := bare_contact_of_independent_thirteen hNo14 hI hcard hxOut
    have hau : a = u := by
      by_contra hne
      exact hNoOther a ha hne hax
    exact ⟨u, mem_inter.mpr ⟨hau ▸ ha, huU⟩, hux,
      fun y hy => hNoOther y (mem_of_mem_erase hy) (ne_of_mem_erase hy)⟩
  have hCount : P.card + C.card = F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change F.card ≤ 4 * L.card + (I ∩ U).card
  omega

/-- In a four-clique-free graph, at most three outsiders can have no ambient bare
contact with an independent twelve-set. -/
theorem bare_residual_card_le_three_of_independent_twelve {I R : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 12) (hIR : Disjoint I R)
    (hbare : ∀ i ∈ I, ∀ r ∈ R, ¬ Bare G i r) : R.card ≤ 3 := by
  classical
  have hclique : G.IsClique (R : Set (Fin n)) := by
    intro x hx y hy hne
    by_contra hxy
    have hpair : G.IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb _
      change a ∈ ({x, y} : Finset (Fin n)) at ha
      change b ∈ ({x, y} : Finset (Fin n)) at hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl
      · exact hxy
      · exact fun h => hxy h.symm
      · exact G.irrefl
    have hsub : ({x, y} : Finset (Fin n)) ⊆ R := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hx
      · exact hy
    have hsafe := safe_union_of_independent hI hpair (fun i hi v hv => hbare i hi v (hsub hv))
    have hbound := hNo14 _ hsafe
    rw [card_union_of_disjoint (hIR.mono_right hsub), hcard] at hbound
    simp [hne] at hbound
  by_contra! hlarge
  obtain ⟨T, hTR, hT⟩ := exists_subset_card_eq (show 4 ≤ R.card by omega)
  exact hG T ⟨hclique.subset hTR, hT⟩

/-- At twelve anchors, exclusive lows of highs other than the mark use a
low-to-low contact, one of the three residual places, or their own private slot. -/
theorem marked_exclusive_lows_le_of_independent_twelve {I H U F : Finset (Fin n)}
    {v : Fin n} (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 12)
    (hv : v ∈ H) (hvU : v ∉ U) (hFH : Disjoint F H)
    (hLow : ∀ a ∈ I \ H, bareDegree G a ≤ 5) (hMark : ∀ a ∈ I \ H, Bare G v a)
    (hExclusive : ∀ x ∈ F, ∃ u ∈ U, Bare G u x ∧ ∀ y ∈ H, y ≠ u → ¬ Bare G y x) :
    F.card ≤ 4 * (I \ H).card + 3 + 2 * (I ∩ U).card := by
  classical
  let L := I \ H
  let C := F.filter fun x => ∃ a ∈ L, Bare G a x
  let R := (F \ C).filter fun x => ∀ a ∈ I, ¬ Bare G a x
  let P := (F \ C) \ R
  have hDisj : Disjoint I F := Finset.disjoint_left.mpr (by
    intro x hxI hxF
    obtain ⟨u, huU, _, hunique⟩ := hExclusive x hxF
    have hxL : x ∈ L := mem_sdiff.mpr ⟨hxI, fun hxH => Finset.disjoint_left.mp hFH hxF hxH⟩
    have hvne : v ≠ u := fun heq => hvU (heq.symm ▸ huU)
    exact hunique v hv hvne (hMark x hxL))
  have hvNotC : v ∉ C := fun h => Finset.disjoint_left.mp hFH (mem_filter.mp h).1 hv
  have hTouched : C.card ≤ 4 * L.card :=
    card_bare_touched_le_four_per_anchor hvNotC hLow hMark
      (fun _ hx => (mem_filter.mp hx).2)
  have hResSub : R ⊆ F \ C := filter_subset _ _
  have hResidual : R.card ≤ 3 :=
    bare_residual_card_le_three_of_independent_twelve hG hNo14 hI hcard
      (hDisj.mono_right (hResSub.trans sdiff_subset)) (fun a ha x hx => (mem_filter.mp hx).2 a ha)
  have hPrivate : P.card ≤ 2 * (I ∩ U).card := by
    have hPF : P ⊆ F := (sdiff_subset : P ⊆ F \ C).trans sdiff_subset
    have hContacts (x : Fin n) (hx : x ∈ P) :
        ∃ u ∈ I ∩ U, Bare G u x ∧ ∀ a ∈ I.erase u, ¬ Bare G a x := by
      obtain ⟨hxMiss, hxNotR⟩ := mem_sdiff.mp hx
      obtain ⟨hxF, hxNotC⟩ := mem_sdiff.mp hxMiss
      obtain ⟨u, huU, hux, hunique⟩ := hExclusive x hxF
      have hNoOther (a : Fin n) (ha : a ∈ I) (hne : a ≠ u) : ¬ Bare G a x := by
        by_cases haH : a ∈ H
        · exact hunique a haH hne
        · intro hax
          exact hxNotC (mem_filter.mpr ⟨hxF, a, mem_sdiff.mpr ⟨ha, haH⟩, hax⟩)
      have huI : u ∈ I := by
        by_contra huOut
        exact hxNotR (mem_filter.mpr ⟨hxMiss, fun a ha => hNoOther a ha (fun h => huOut (h ▸ ha))⟩)
      exact ⟨u, mem_inter.mpr ⟨huI, huU⟩, hux,
        fun a ha => hNoOther a (mem_of_mem_erase ha) (ne_of_mem_erase ha)⟩
    simpa [hcard] using bare_private_card_le_anchor_subset hNo14 hI
      (inter_subset_left : I ∩ U ⊆ I) (hDisj.mono_right hPF) hContacts
  have hCount := card_sdiff_add_card_eq_card (filter_subset (fun x => ∃ a ∈ L, Bare G a x) F)
  change (F \ C).card + C.card = F.card at hCount
  have hSplit := card_sdiff_add_card_eq_card hResSub
  change P.card + R.card = (F \ C).card at hSplit
  change F.card ≤ 4 * L.card + 3 + 2 * (I ∩ U).card
  omega

/-- Eight leaves with eight low bare contacts each and at least 32 exclusive lows
force at least 26 bare contacts from the five remaining low anchors. The counted
contacts cover all but eight exclusive lows and all lows outside the leaf union
and the five anchors. -/
theorem star_leaf_bare_contact_lower_bound {exclusive covered : ℕ}
    (hexclusive : 32 ≤ exclusive) (houtside : covered ≤ 50)
    (hleaves : exclusive + 2 * (covered - exclusive) ≤ 64) :
    26 ≤ exclusive - 8 + (50 - covered) := by
  omega

/-- Combine safe sets by checking bare edges and triangles that cross between them. -/
theorem safe_union_of_no_cross_triangle {A B : Finset (Fin n)}
    (hA : Safe G A) (hB : Safe G B)
    (hbare : ∀ a ∈ A, ∀ b ∈ B, ¬ Bare G a b)
    (hAAB : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ¬ (G.Adj a a' ∧ G.Adj a b ∧ G.Adj a' b))
    (hBBA : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, ¬ (G.Adj b b' ∧ G.Adj b a ∧ G.Adj b' a)) :
    Safe G (A ∪ B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB <;>
      rcases mem_union.mp hc with hcA | hcB
    · exact hA.1 a haA b hbA c hcA ⟨hab, hac, hbc⟩
    · exact hAAB a haA b hbA c hcB ⟨hab, hac, hbc⟩
    · exact hAAB a haA c hcA b hbB ⟨hac, hab, hbc.symm⟩
    · exact hBBA b hbB c hcB a haA ⟨hbc, hab.symm, hac.symm⟩
    · exact hAAB b hbA c hcA a haB ⟨hbc, hab.symm, hac.symm⟩
    · exact hBBA a haB c hcB b hbA ⟨hac, hab, hbc.symm⟩
    · exact hBBA a haB b hbB c hcA ⟨hab, hac, hbc⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
    · exact hA.2 a haA b hbA hab
    · exact hbare a haA b hbB hab
    · exact hbare b hbA a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

/-- Safe sets can be combined when all ordinary edges between them are absent. -/
theorem safe_union_of_anticomplete {A B : Finset (Fin n)} (hA : Safe G A) (hB : Safe G B)
    (hCross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : Safe G (A ∪ B) := by
  refine safe_union_of_no_cross_triangle hA hB ?_ ?_ ?_
  · intro a ha b hb hab
    exact hCross a ha b hb hab.1
  · intro a ha _ _ b hb hTriangle
    exact hCross a ha b hb hTriangle.2.1
  · intro b hb _ _ a ha hTriangle
    exact hCross a ha b hb hTriangle.2.1.symm

/-- An anticomplete safe continuation has the full remaining size budget. -/
theorem no_safe_fourteen_anticomplete_budget {A B : Finset (Fin n)}
    (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) (hA : Safe G A) (hB : Safe G B)
    (hDisjoint : Disjoint A B) (hCross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    A.card + B.card ≤ 13 := by
  by_contra! hLarge
  apply hNoSafe
  refine ⟨A ∪ B, ?_, safe_union_of_anticomplete hA hB hCross⟩
  rw [card_union_of_disjoint hDisjoint]
  omega

/-- Safety in an induced subgraph persists when its vertices are mapped into the host. -/
theorem safe_map_comap {r : ℕ} (e : Fin r ↪ Fin n) {S : Finset (Fin r)}
    (hS : Safe (G.comap e) S) : Safe G (S.map e) := by
  constructor
  · intro a ha b hb c hc hTriangle
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hc
    exact hS.1 x hx y hy z hz hTriangle
  · intro a ha b hb hBare
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    apply hS.2 x hx y hy
    refine ⟨hBare.1, ?_⟩
    rintro ⟨z, hzx, hzy⟩
    exact hBare.2 ⟨e z, hzx, hzy⟩

/-- A uniform small-order safety theorem bounds the vertices anticomplete to a safe set. -/
theorem card_lt_of_anticomplete_safe_threshold {A R : Finset (Fin n)} {r k : ℕ}
    (hG : G.CliqueFree 4) (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S)
    (hA : Safe G A) (hDisjoint : Disjoint A R)
    (hCross : ∀ a ∈ A, ∀ b ∈ R, ¬ G.Adj a b) (hSize : 14 ≤ A.card + k)
    (hSmall : ∀ Q : SimpleGraph (Fin r), Q.CliqueFree 4 →
      ∃ S, k ≤ S.card ∧ Safe Q S) : R.card < r := by
  classical
  by_contra! hLarge
  obtain ⟨R', hSub, hCard⟩ := exists_subset_card_eq hLarge
  let e := (R'.orderEmbOfFin hCard).toEmbedding
  have he (x : Fin r) : e x ∈ R := hSub (R'.orderEmbOfFin_mem hCard x)
  obtain ⟨S, hCardS, hSafeS⟩ := hSmall (G.comap e)
    (hG.comap (SimpleGraph.Embedding.comap e G).isContained)
  have hMap : S.map e ⊆ R := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_map.mp ha
    exact he x
  have hBudget := no_safe_fourteen_anticomplete_budget hNoSafe hA (safe_map_comap e hSafeS)
    (hDisjoint.mono_right hMap) (fun a ha b hb => hCross a ha b (hMap hb))
  rw [card_map] at hBudget
  omega

private theorem safe_of_triangle_free_with_common_neighbor {R : Finset (Fin n)} {u : Fin n}
    (htriangle : G.CliqueFreeOn (R : Set (Fin n)) 3) (hlink : ∀ r ∈ R, G.Adj u r) :
    Safe G R := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hclique : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine htriangle ?_ hclique
    intro d hd
    change d ∈ ({a, b, c} : Finset (Fin n)) at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · intro a ha b hb hab
    exact hab.2 ⟨u, hlink a ha, hlink b hb⟩

/-- A compatible triangle-free five-set in the link of a discarded anchor replaces two
anchors of an independent eleven-set, giving a safe fourteen-set. -/
theorem safe_fourteen_of_erase_two_and_link {I R : Finset (Fin n)} {u v : Fin n}
    (hI : G.IsIndepSet (I : Set (Fin n))) (hIcard : I.card = 11)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R) (hRcard : R.card = 5)
    (htriangle : G.CliqueFreeOn (R : Set (Fin n)) 3) (hlink : ∀ r ∈ R, G.Adj u r)
    (hmiss : ∀ a ∈ (I.erase u).erase v, ∀ r ∈ R, ¬ G.Adj a r) :
    Safe G (((I.erase u).erase v) ∪ R) ∧ (((I.erase u).erase v) ∪ R).card = 14 := by
  let A := (I.erase u).erase v
  have hAsub : A ⊆ I := (erase_subset v _).trans (erase_subset u I)
  have hA : G.IsIndepSet (A : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (hAsub ha) (hAsub hb) hab
  refine ⟨?_, ?_⟩
  · apply safe_union_of_no_cross_triangle (safe_of_independent hA)
      (safe_of_triangle_free_with_common_neighbor htriangle hlink)
    · exact fun a ha b hb hab => hmiss a ha b hb hab.1
    · exact fun a ha _ _ b hb hab => hmiss a ha b hb hab.2.1
    · exact fun b hb _ _ a ha hba => hmiss a ha b hb hba.2.1.symm
  · have hv' : v ∈ I.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
    change (A ∪ R).card = 14
    rw [card_union_of_disjoint (hIR.mono_left hAsub), hRcard]
    dsimp [A]
    rw [card_erase_of_mem hv', card_erase_of_mem hu, hIcard]

/-- The ordinary-unique vertices in an anchor's residue link can be retained alongside an
independent subset of that link, its private group, and the other anchors. -/
theorem safe_link_union_private {I P U J : Finset (Fin n)} {i : Fin n}
    (hG : G.CliqueFree 4) (hI : G.IsIndepSet (I : Set (Fin n)))
    (hP : G.IsIndepSet (P : Set (Fin n))) (hJ : G.IsIndepSet (J : Set (Fin n)))
    (hspoke : ∀ p ∈ P, Bare G i p)
    (hprivate : ∀ a ∈ I.erase i, ∀ p ∈ P, ¬ Bare G a p)
    (hlink : ∀ r ∈ U ∪ J, G.Adj i r)
    (hcompat : ∀ a ∈ I.erase i, ∀ r ∈ U ∪ J, ¬ Bare G a r)
    (hunique : ∀ x ∈ U, ∀ a ∈ I.erase i, ¬ G.Adj x a) :
    Safe G ((I.erase i ∪ P) ∪ (U ∪ J)) := by
  let A := I.erase i
  let B := A ∪ P
  let T := U ∪ J
  have hA : G.IsIndepSet (A : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have htriangle : G.CliqueFreeOn (T : Set (Fin n)) 3 := by
    intro S hS hclique
    exact hG _ (hclique.insert (a := i) (fun r hr => hlink r (hS hr)))
  have hmiss {p r : Fin n} (hp : p ∈ P) (hr : r ∈ T) : ¬ G.Adj p r :=
    fun hadj => (hspoke p hp).2 ⟨r, (hlink r hr).symm, hadj.symm⟩
  have hanchor {a r : Fin n} (ha : a ∈ B) (hr : r ∈ T) (har : G.Adj a r) : a ∈ A :=
    (mem_union.mp ha).resolve_right (fun hp => hmiss hp hr har)
  apply safe_union_of_no_cross_triangle hB
    (safe_of_triangle_free_with_common_neighbor htriangle hlink)
  · intro a ha r hr har
    exact hcompat a (hanchor ha hr har.1) r hr har
  · rintro a ha b hb r hr ⟨hab, har, hbr⟩
    exact hA (hanchor ha hr har) (hanchor hb hr hbr) hab.ne hab
  · rintro r hr s hs a ha ⟨hrs, hra, hsa⟩
    rcases mem_union.mp hr with hrU | hrJ
    · exact hunique r hrU a (hanchor ha hr hra.symm) hra
    rcases mem_union.mp hs with hsU | hsJ
    · exact hunique s hsU a (hanchor ha hs hsa.symm) hsa
    · exact hJ hrJ hsJ hrs.ne hrs

end Erdos151.Order67
