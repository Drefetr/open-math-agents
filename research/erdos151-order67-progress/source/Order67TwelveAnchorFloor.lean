import Order67PackingArithmetic
import Order67PrivateGroups
import Order67SupportGraph

/-! The effective bare-contact floor at an ordinary local independent twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph

namespace TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem bare_reverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

noncomputable def residue (I : Finset (Fin 67)) : Finset (Fin 67) :=
  (univ \ I).filter fun x => bareSupport G I x = ∅

noncomputable def privateGroup (I : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  (univ \ I).filter fun x => bareSupport G I x = {a}

noncomputable def ordinaryNeighbors (I : Finset (Fin 67)) (x : Fin 67) : Finset (Fin 67) := by
  classical
  exact univ.filter fun a => a ∈ I ∧ G.Adj x a

noncomputable def ordinaryUnique (I R : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  R.filter fun x => ordinaryNeighbors (G := G) I x = {a}

theorem mem_privateGroup {I : Finset (Fin 67)} {a p : Fin 67} :
    p ∈ privateGroup (G := G) I a ↔ p ∉ I ∧ bareSupport G I p = {a} := by
  simp [privateGroup]

theorem mem_residue {I : Finset (Fin 67)} {x : Fin 67} :
    x ∈ residue (G := G) I ↔ x ∉ I ∧ bareSupport G I x = ∅ := by
  simp [residue]

theorem mem_ordinaryNeighbors {I : Finset (Fin 67)} {a x : Fin 67} :
    a ∈ ordinaryNeighbors (G := G) I x ↔ a ∈ I ∧ G.Adj x a := by
  simp [ordinaryNeighbors]

theorem privateGroup_disjoint {I : Finset (Fin 67)} {a b : Fin 67} (h : a ≠ b) :
    Disjoint (privateGroup (G := G) I a) (privateGroup (G := G) I b) := by
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  exact h (singleton_inj.mp ((mem_privateGroup.mp hpa).2.symm.trans (mem_privateGroup.mp hpb).2))

theorem privateGroup_disjoint_anchors (I : Finset (Fin 67)) (a : Fin 67) :
    Disjoint I (privateGroup (G := G) I a) :=
  Finset.disjoint_left.mpr fun _ hx hp => (mem_privateGroup.mp hp).1 hx

theorem residue_disjoint_privateGroup (I : Finset (Fin 67)) (a : Fin 67) :
    Disjoint (residue (G := G) I) (privateGroup (G := G) I a) := by
  apply Finset.disjoint_left.mpr
  intro p hr hp
  have h := (mem_residue.mp hr).2.symm.trans (mem_privateGroup.mp hp).2
  simp at h

theorem privateGroup_bare {I : Finset (Fin 67)} {a p : Fin 67}
    (hp : p ∈ privateGroup (G := G) I a) : Bare G a p := by
  have hm : a ∈ bareSupport G I p := by rw [(mem_privateGroup.mp hp).2]; simp
  exact bare_reverse (mem_bareSupport.mp hm).2

theorem privateGroup_independent (I : Finset (Fin 67)) (a : Fin 67) :
    G.IsIndepSet (privateGroup (G := G) I a) := by
  intro p hp q hq _ hAdj
  exact (privateGroup_bare hp).2 ⟨q, (privateGroup_bare hq).1.symm, hAdj.symm⟩

theorem privateGroup_pair_compatible {I : Finset (Fin 67)} {a : Fin 67} :
    ∀ j ∈ I.erase a, ∀ p ∈ privateGroup (G := G) I a, ¬ Bare G j p := by
  intro j hj p hp hb
  have hm := mem_bareSupport.mpr ⟨mem_of_mem_erase hj, bare_reverse hb⟩
  exact (mem_erase.mp hj).1 (by simpa only [(mem_privateGroup.mp hp).2, mem_singleton] using hm)

theorem residue_misses_anchors {I : Finset (Fin 67)} {x : Fin 67}
    (hx : x ∈ residue (G := G) I) (a : Fin 67) (ha : a ∈ I) : ¬ Bare G x a := by
  intro hb
  have hm := mem_bareSupport.mpr ⟨ha, hb⟩
  simp [(mem_residue.mp hx).2] at hm

theorem residue_clique {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 12) :
    G.IsClique (residue (G := G) I : Set (Fin 67)) := by
  intro x hx y hy hne
  exact bareUncovered_adj_of_independent_twelve hNo14 hI hSize
    (mem_residue.mp hx).1 (mem_residue.mp hy).1 hne
    (mem_residue.mp hx).2 (mem_residue.mp hy).2

theorem privateGroup_card_sum (I : Finset (Fin 67)) :
    (∑ a ∈ I, (privateGroup (G := G) I a).card) =
      ((univ \ I).filter fun p => bareContacts G I p = 1).card := by
  classical
  rw [← card_biUnion (fun _ _ _ _ h => privateGroup_disjoint h)]
  congr 1
  ext p
  simp only [mem_biUnion, mem_privateGroup, mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨a, _, hout, hs⟩
    simpa [← card_bareSupport, hs] using hout
  · intro ⟨hout, hp⟩
    have hOne : (bareSupport G I p).card = 1 := (card_bareSupport I p).trans hp
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hm : a ∈ bareSupport G I p := by rw [ha]; simp
    exact ⟨a, (mem_bareSupport.mp hm).1, hout, ha⟩

theorem ordinaryUnique_card_sum (I R : Finset (Fin 67)) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) =
      (R.filter fun p => (ordinaryNeighbors (G := G) I p).card = 1).card := by
  classical
  have hDis : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      Disjoint (ordinaryUnique (G := G) I R a) (ordinaryUnique (G := G) I R b) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact hab (singleton_inj.mp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  rw [← card_biUnion hDis]
  congr 1
  ext p
  simp only [mem_biUnion, ordinaryUnique, mem_filter]
  constructor
  · rintro ⟨a, _, hp, hs⟩
    exact ⟨hp, by rw [hs]; simp⟩
  · intro ⟨hp, hOne⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp hOne
    have hm : a ∈ ordinaryNeighbors (G := G) I p := by rw [ha]; simp
    exact ⟨a, (mem_ordinaryNeighbors.mp hm).1, hp, ha⟩

noncomputable def crossContacts (I R : Finset (Fin 67)) (a : Fin 67) : Nat := by
  classical
  exact ∑ x ∈ R, ((privateGroup (G := G) I a).filter (G.Adj x)).card

open Classical in
/-- The residual degree sum pays for its internal edges, all ordinary anchor
contacts, and contacts to the disjoint private groups. -/
theorem residue_degree_budget_counting {I : Finset (Fin 67)}
    (hDegree : ∀ x, G.degree x ≤ 13) :
    let R := residue (G := G) I
    (∑ x ∈ R, (R.filter (G.Adj x)).card) + (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let Q := I.biUnion P
  have hIR : Disjoint I R := Finset.disjoint_left.mpr fun _ hi hr => (mem_residue.mp hr).1 hi
  have hIQ : Disjoint I Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (privateGroup_disjoint_anchors (G := G) I a) hx ha
  have hRQ : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (residue_disjoint_privateGroup (G := G) I a) hx ha
  have hStep (x : Fin 67) (hx : x ∈ R) :
      (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
        (∑ a ∈ I, ((P a).filter (G.Adj x)).card) ≤ G.degree x := by
    have hI : I.filter (G.Adj x) = ordinaryNeighbors (G := G) I x := by
      ext y
      simp [mem_ordinaryNeighbors]
    have hQ : (Q.filter (G.Adj x)).card = ∑ a ∈ I, ((P a).filter (G.Adj x)).card := by
      rw [show Q = I.biUnion P by rfl, filter_biUnion]
      exact card_biUnion fun a _ b _ hab =>
        (privateGroup_disjoint (G := G) hab).mono (filter_subset _ _) (filter_subset _ _)
    let T := ((R ∪ I) ∪ Q).filter (G.Adj x)
    have hSub : T ⊆ G.neighborFinset x :=
      fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    have hCard : T.card = (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
        (∑ a ∈ I, ((P a).filter (G.Adj x)).card) := by
      have hBothQ : Disjoint (R ∪ I) Q := Finset.disjoint_union_left.mpr ⟨hRQ, hIQ⟩
      rw [show T = ((R ∪ I) ∪ Q).filter (G.Adj x) by rfl, filter_union,
        card_union_of_disjoint (hBothQ.mono (filter_subset _ _) (filter_subset _ _)),
        filter_union, card_union_of_disjoint (hIR.symm.mono (filter_subset _ _) (filter_subset _ _)),
        hI, hQ]
    rw [← hCard, ← G.card_neighborFinset_eq_degree]
    exact card_le_card hSub
  have hLow := sum_le_sum hStep
  simp only [sum_add_distrib] at hLow
  have hCross :
      (∑ x ∈ R, ∑ a ∈ I, ((P a).filter (G.Adj x)).card) =
        ∑ a ∈ I, crossContacts (G := G) I R a := sum_comm
  rw [hCross] at hLow
  exact hLow.trans (by simpa [Nat.mul_comm] using sum_le_sum (s := R) (fun x _ => hDegree x))

open Classical in
/-- In a clique residue each vertex contributes one internal contact to
every other residue vertex. -/
theorem residue_degree_budget {I : Finset (Fin 67)}
    (hDegree : ∀ x, G.degree x ≤ 13)
    (hClique : G.IsClique (residue (G := G) I : Set (Fin 67))) :
    let R := residue (G := G) I
    R.card * (R.card - 1) + (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card := by
  classical
  let R := residue (G := G) I
  have hR (x : Fin 67) (hx : x ∈ R) : (R.filter (G.Adj x)).card = R.card - 1 := by
    have hFilter : R.filter (G.Adj x) = R.erase x := by
      ext y
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hy, hxy⟩ => ⟨hxy.ne.symm, hy⟩,
        fun ⟨hney, hy⟩ => ⟨hy, hClique hx hy hney.symm⟩⟩
    rw [hFilter, card_erase_of_mem hx]
  have hSum : (∑ x ∈ R, (R.filter (G.Adj x)).card) = R.card * (R.card - 1) := by
    calc
      _ = ∑ _x ∈ R, (R.card - 1) := sum_congr rfl hR
      _ = _ := by simp
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
    (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card at hBudget
  rwa [hSum] at hBudget

private theorem unique_privateAt {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    OrdinaryPrivateAt G I a x := by
  have heq := (mem_filter.mp hx).2
  have ha : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
  refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp ha).2, ?_⟩
  intro j hj hne hadj
  have hm := mem_ordinaryNeighbors.mpr ⟨hj, hadj⟩
  exact hne (by simpa only [heq, mem_singleton] using hm)

private theorem unique_card_le_two {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) (ha : a ∈ I) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 2 := by
  by_contra! h
  obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq
    (show 3 ≤ (ordinaryUnique (G := G) I (residue (G := G) I) a).card by omega)
  have hTriangle : G.IsNClique 3 T :=
    ⟨fun x hx y hy hne => hLocal.2 a ha x y (unique_privateAt (hT hx)) (unique_privateAt (hT hy)) hne,
      hCard⟩
  exact hG _ (hTriangle.insert (a := a) (fun x hx => (unique_privateAt (hT hx)).2.1.symm))

private theorem unique_card_le_one_of_near {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 12)
    (ha : a ∈ I) (hNear : (privateGroup (G := G) I a).card = 1) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 1 := by
  let R := residue (G := G) I
  exact near_saturated_unique_card_le_one hNo14 ha (by simp [hNear, hSize])
    (privateGroup_disjoint_anchors I a) hI (privateGroup_independent I a)
    privateGroup_pair_compatible (fun _ => privateGroup_bare)
    (Finset.disjoint_union_right.mpr
      ⟨(Finset.disjoint_left.mpr fun _ hx hi => (mem_residue.mp (mem_filter.mp hx).1).1 hi),
        (residue_disjoint_privateGroup I a).mono_left (filter_subset _ R)⟩)
    (fun _ hx => ⟨(unique_privateAt hx).2.1.symm,
      fun j hj => (unique_privateAt hx).2.2 j (mem_of_mem_erase hj) (mem_erase.mp hj).1⟩)

open Classical in
private theorem count_contacted_le_cross {I R : Finset (Fin 67)} (a : Fin 67) :
    ((R.filter fun x => ∃ p ∈ privateGroup (G := G) I a, G.Adj x p).card) ≤
      crossContacts (G := G) I R a := by
  classical
  rw [card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro x _
  split
  · rename_i hHit
    obtain ⟨p, hp, hadj⟩ := hHit
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hadj⟩⟩
  · exact Nat.zero_le _

private theorem saturated_residual_meets {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 12)
    (ha : a ∈ I) (hSat : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ residue (G := G) I) : ∃ p ∈ privateGroup (G := G) I a, G.Adj x p :=
  saturated_private_residual_meets hNo14 ha (by omega) (privateGroup_disjoint_anchors I a)
    hI (privateGroup_independent I a) privateGroup_pair_compatible
    (fun h => (mem_union.mp h).elim (mem_residue.mp hx).1
      (Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hx))
    (residue_misses_anchors hx)

private theorem saturated_cross_and_no_ordinary {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 12)
    (ha : a ∈ I) (hSat : (privateGroup (G := G) I a).card = 2) :
    let R := residue (G := G) I
    R.card ≤ crossContacts (G := G) I R a ∧ ∀ x ∈ R, ¬ G.Adj x a := by
  classical
  have hAll : ∀ x ∈ residue (G := G) I, ∃ p ∈ privateGroup (G := G) I a, G.Adj x p :=
    fun _ => saturated_residual_meets hNo14 hI hSize ha hSat
  have hFilter : (residue (G := G) I).filter (fun x => ∃ p ∈ privateGroup (G := G) I a, G.Adj x p) =
      residue (G := G) I := filter_true_of_mem hAll
  refine ⟨?_, ?_⟩
  · have h := count_contacted_le_cross (G := G) (I := I) (R := residue (G := G) I) a
    rwa [hFilter] at h
  · intro x hx hadj
    obtain ⟨p, hp, hxp⟩ := hAll x hx
    exact (privateGroup_bare hp).2 ⟨x, hadj, hxp⟩

private theorem residue_pair_not_bare {I : Finset (Fin 67)} {x y : Fin 67}
    (hClique : G.IsClique (residue (G := G) I : Set (Fin 67)))
    (hCard : (residue (G := G) I).card = 3)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I) (hne : x ≠ y) :
    ¬ Bare G x y := by
  have hlt : ({x, y} : Finset (Fin 67)).card < (residue (G := G) I).card := by simp [hCard, hne]
  obtain ⟨z, hz, hzOff⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzNe : z ≠ x ∧ z ≠ y := by simpa using hzOff
  exact fun h => h.2 ⟨z, hClique hz hx hzNe.1, hClique hz hy hzNe.2⟩

private theorem near_group_cross_two {I : Finset (Fin 67)} {a x : Fin 67}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 12)
    (hClique : G.IsClique (residue (G := G) I : Set (Fin 67)))
    (hCard : (residue (G := G) I).card = 3)
    (ha : a ∈ I) (hNear : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    2 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  classical
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  let hit (u : Fin 67) := ∃ p ∈ P, G.Adj u p
  have hxR : x ∈ R := (mem_filter.mp hx).1
  have hxP (p : Fin 67) (hp : p ∈ P) : ¬ G.Adj x p :=
    fun h => (privateGroup_bare hp).2 ⟨x, (unique_privateAt hx).2.1, h⟩
  have hOut {u : Fin 67} (hu : u ∈ R) : u ∉ I ∪ P :=
    fun h => (mem_union.mp h).elim (mem_residue.mp hu).1
      (Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hu)
  have hHit (y : Fin 67) (hy : y ∈ R.erase x) : hit y := by
    by_contra! hyMiss
    have hyR := mem_of_mem_erase hy
    have hne := (mem_erase.mp hy).1.symm
    exact near_saturated_pair_absurd hNo14 ha (by simp [hSize, hNear])
      (privateGroup_disjoint_anchors I a) hI (privateGroup_independent I a)
      privateGroup_pair_compatible (hOut hxR) (hOut hyR) hne hxP (fun p hp h => hyMiss ⟨p, hp, h⟩)
      (fun j hj => residue_misses_anchors hxR j (mem_of_mem_erase hj))
      (fun j hj => residue_misses_anchors hyR j (mem_of_mem_erase hj))
      (residue_pair_not_bare hClique hCard hxR hyR hne)
      (fun _ j hj h => (unique_privateAt hx).2.2 j (mem_of_mem_erase hj) (mem_erase.mp hj).1 h.1)
  have hSub : R.erase x ⊆ R.filter hit := fun y hy => mem_filter.mpr ⟨mem_of_mem_erase hy, hHit y hy⟩
  have hTwo : (R.erase x).card = 2 := by rw [card_erase_of_mem hxR, hCard]
  exact hTwo.ge.trans ((card_le_card hSub).trans (count_contacted_le_cross a))

theorem ordinary_residue_contacts {I : Finset (Fin 67)} (hLocal : OrdinaryLocal G I) :
    let R := residue (G := G) I
    R.card ≤ ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card ∧
      2 * R.card ≤ (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
        ∑ a ∈ I, (ordinaryUnique (G := G) I R a).card := by
  classical
  let R := residue (G := G) I
  let N := ordinaryNeighbors (G := G) I
  have hPos (x : Fin 67) (hx : x ∈ R) : 0 < (N x).card := by
    obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp hx).1
    exact card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
  constructor
  · have hLe (x : Fin 67) (hx : x ∈ R) : (1 : Nat) ≤ (N x).card := hPos x hx
    simpa using sum_le_sum (s := R) hLe
  · have hUnique : (R.filter fun x => (N x).card = 1).card =
        ∑ x ∈ R, if (N x).card = 1 then (1 : Nat) else 0 := by
      rw [← sum_filter]
      simp
    rw [ordinaryUnique_card_sum]
    change 2 * R.card ≤ (∑ x ∈ R, (N x).card) + (R.filter fun x => (N x).card = 1).card
    rw [hUnique, ← sum_add_distrib]
    have hSum : (∑ _x ∈ R, (2 : Nat)) = 2 * R.card := by simp [Nat.mul_comm]
    rw [← hSum]
    apply sum_le_sum
    intro x hx
    have := hPos x hx
    split <;> omega

private theorem sum_over_three_classes {α : Type*} (s : Finset α) (p f : α → Nat)
    (hRange : ∀ a ∈ s, p a ≤ 2) :
    (∑ x ∈ s, f x) = (∑ x ∈ s.filter (fun a => p a = 0), f x) +
      (∑ x ∈ s.filter (fun a => p a = 1), f x) + ∑ x ∈ s.filter (fun a => p a = 2), f x := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have h : p a = 0 ∨ p a = 1 ∨ p a = 2 := by have := hRange a ha; omega
  rcases h with hp | hp | hp <;> simp [hp]

private theorem residue_triangle_equal_neighbors_absurd {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 12)
    (hClique : G.IsClique (residue (G := G) I : Set (Fin 67)))
    (hCard : (residue (G := G) I).card = 3)
    (hNSize : ∀ x ∈ residue (G := G) I, (ordinaryNeighbors (G := G) I x).card = 2)
    (hAtNear : ∀ x ∈ residue (G := G) I, ∀ a ∈ ordinaryNeighbors (G := G) I x,
      (privateGroup (G := G) I a).card = 1)
    (hNearNo : ∀ a ∈ I, (privateGroup (G := G) I a).card = 1 →
      ∀ x ∈ residue (G := G) I, ∀ p ∈ privateGroup (G := G) I a, ¬ G.Adj x p) : False := by
  classical
  let R := residue (G := G) I
  let N := ordinaryNeighbors (G := G) I
  let P := privateGroup (G := G) I
  have hEqual (x y : Fin 67) (hx : x ∈ R) (hy : y ∈ R) : N x = N y := by
    by_contra hNe
    have hxy : x ≠ y := fun h => hNe (congrArg N h)
    have hInter : (N x ∩ N y).card ≤ 1 := by
      by_contra! hTwo
      have hSubX : N x ∩ N y ⊆ N x := inter_subset_left
      have hSubY : N x ∩ N y ⊆ N y := inter_subset_right
      have hCardX : (N x).card = 2 := hNSize x hx
      have hCardY : (N y).card = 2 := hNSize y hy
      exact hNe ((eq_of_subset_of_card_le hSubX (by omega)).symm.trans
        (eq_of_subset_of_card_le hSubY (by omega)))
    obtain ⟨a, haNx, hCommon⟩ : ∃ a ∈ N x, N x ∩ N y ⊆ {a} := by
      by_cases hEmpty : N x ∩ N y = ∅
      · obtain ⟨a, ha⟩ := card_pos.mp (by rw [show (N x).card = 2 from hNSize x hx]; decide)
        exact ⟨a, ha, by simp [hEmpty]⟩
      · have hOne : (N x ∩ N y).card = 1 := by
          have := card_pos.mpr (nonempty_iff_ne_empty.mpr hEmpty)
          omega
        obtain ⟨a, ha⟩ := card_eq_one.mp hOne
        have hm : a ∈ N x ∩ N y := by rw [ha]; simp
        exact ⟨a, mem_inter.mp hm |>.1, ha.le⟩
    have haI := (mem_ordinaryNeighbors.mp haNx).1
    have haOne : (P a).card = 1 := hAtNear x hx a haNx
    have hOut {u : Fin 67} (hu : u ∈ R) : u ∉ I ∪ P a :=
      fun h => (mem_union.mp h).elim (mem_residue.mp hu).1
        (Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hu)
    exact near_saturated_pair_absurd hNo14 haI (by simp [P, haOne, hSize])
      (privateGroup_disjoint_anchors I a) hI (privateGroup_independent I a)
      privateGroup_pair_compatible (hOut hx) (hOut hy) hxy
      (hNearNo a haI haOne x hx) (hNearNo a haI haOne y hy)
      (fun j hj => residue_misses_anchors hx j (mem_of_mem_erase hj))
      (fun j hj => residue_misses_anchors hy j (mem_of_mem_erase hj))
      (residue_pair_not_bare hClique hCard hx hy hxy)
      (fun _ j hj h => (mem_erase.mp hj).1 (mem_singleton.mp
        (hCommon (mem_inter.mpr ⟨mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hj, h.1⟩,
          mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hj, h.2⟩⟩))))
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [show R.card = 3 from hCard]; decide)
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [show (N x).card = 2 from hNSize x hx]; decide)
  have hTriangle : G.IsNClique 3 R := ⟨hClique, hCard⟩
  have hAdj (y : Fin 67) (hy : y ∈ R) : G.Adj a y := by
    have hyA : a ∈ N y := (hEqual x y hx hy) ▸ ha
    exact (mem_ordinaryNeighbors.mp hyA).2.symm
  exact hG _ (hTriangle.insert hAdj)

open Classical in
/-- The effective bare-contact sum of an ordinary local twelve in an
order-67 counterexample is at least 84. -/
theorem effective_floor {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hDegree : ∀ x, G.degree x ≤ 13) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hSize : I.card = 12) : 84 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  by_contra! hSmall
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let N := ordinaryNeighbors (G := G) I
  let U := ordinaryUnique (G := G) I R
  let C := crossContacts (G := G) I R
  let A (j : Nat) := I.filter fun a => (P a).card = j
  let z := R.card
  let c (j : Nat) := (A j).card
  let q (j : Nat) := ∑ a ∈ A j, (U a).card
  let d (j : Nat) := ∑ a ∈ A j, C a
  let ordinary := ∑ x ∈ R, (N x).card
  have hClique := residue_clique hNo14 hI hSize
  have hRBound : z ≤ 3 := by
    by_contra! hFour
    obtain ⟨T, hT, hFourSize⟩ := exists_subset_card_eq (show 4 ≤ R.card by omega)
    exact hG T ⟨hClique.subset hT, hFourSize⟩
  have hPBound (a : Fin 67) (ha : a ∈ I) : (P a).card ≤ 2 :=
    barePrivate_card_le_two_of_independent_twelve hNo14 hI hSize ha
      (fun _ hp => (mem_privateGroup.mp hp).2)
  have hSum (f : Fin 67 → Nat) :
      (∑ a ∈ I, f a) = (∑ a ∈ A 0, f a) + (∑ a ∈ A 1, f a) + ∑ a ∈ A 2, f a :=
    sum_over_three_classes I (fun a => (P a).card) f hPBound
  have hCounts : c 0 + c 1 + c 2 = 12 := by
    simpa [c, hSize] using (hSum (fun _ => 1)).symm
  have hPCount (j : Nat) : (∑ a ∈ A j, (P a).card) = j * c j := by
    rw [sum_congr rfl (fun a ha => (mem_filter.mp ha).2)]
    simp only [sum_const, smul_eq_mul]
    exact Nat.mul_comm _ _
  have hPrivate : (∑ a ∈ I, (P a).card) = c 1 + 2 * c 2 := by
    rw [hSum, hPCount, hPCount, hPCount]
    simp
  have hEffective : 2 * (55 - z) - (c 1 + 2 * c 2) ≤ 83 := by
    have hZero : (univ \ I).filter (fun x => bareContacts G I x = 0) = R := by
      ext x
      simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
    have hOut : (univ \ I).card = 55 := by simp [card_sdiff, hSize]
    have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
    rw [hZero, hOut] at hCovered
    have h := effective_sum_add_bare_private_count (G := G) I
    rw [← privateGroup_card_sum, hPrivate] at h
    change z + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 55 at hCovered
    omega
  have hQ0 : q 0 ≤ 2 * c 0 := by
    simpa [q, c, Nat.mul_comm] using
      sum_le_sum (s := A 0) (fun a ha => unique_card_le_two hG hLocal (mem_filter.mp ha).1)
  have hQ1 : q 1 ≤ c 1 := by
    simpa [q, c] using sum_le_sum (s := A 1) (fun a ha =>
      unique_card_le_one_of_near hNo14 hI hSize (mem_filter.mp ha).1 (mem_filter.mp ha).2)
  have hQ2 : q 2 = 0 := by
    apply sum_eq_zero
    intro a ha
    obtain ⟨haI, haTwo⟩ := mem_filter.mp ha
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (saturated_cross_and_no_ordinary hNo14 hI hSize haI haTwo).2
      x (mem_filter.mp hx).1 (unique_privateAt hx).2.1
  have hD2 : z * c 2 ≤ d 2 := by
    simpa [d, c, Nat.mul_comm] using sum_le_sum (s := A 2) (fun a ha =>
      (saturated_cross_and_no_ordinary hNo14 hI hSize (mem_filter.mp ha).1 (mem_filter.mp ha).2).1)
  have hD1 (hz : z = 3) : 2 * q 1 ≤ d 1 := by
    unfold q d
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨haI, hOne⟩ := mem_filter.mp ha
    by_cases hNon : (U a).Nonempty
    · obtain ⟨x, hx⟩ := hNon
      have hCap := unique_card_le_one_of_near hNo14 hI hSize haI hOne
      have hNeed := near_group_cross_two hNo14 hI hSize hClique hz haI hOne hx
      change (U a).card ≤ 1 at hCap
      change 2 ≤ C a at hNeed
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hNon]
  obtain ⟨hO, hOQ⟩ := ordinary_residue_contacts hLocal
  change z ≤ ordinary at hO
  rw [hSum (fun a => (U a).card)] at hOQ
  change 2 * z ≤ ordinary + (q 0 + q 1 + q 2) at hOQ
  have hBudget := residue_degree_budget hDegree hClique
  change z * (z - 1) + ordinary + (∑ a ∈ I, C a) ≤ 13 * z at hBudget
  rw [hSum C] at hBudget
  change z * (z - 1) + ordinary + (d 0 + d 1 + d 2) ≤ 13 * z at hBudget
  have hNumber : z * (z - 1) + z * c 2 +
      (z - (2 * c 0 + if z < 3 then c 1 else 0)) ≤ 12 * z := by
    split
    · omega
    · have := hD1 (by omega)
      omega
  obtain ⟨hz, hC0, hC1, hC2⟩ := twelve_anchor_budget_le_83_cases hRBound hCounts hNumber hEffective
  have hA0 : A 0 = ∅ := card_eq_zero.mp hC0
  have hQ0Zero : q 0 = 0 := by simp [q, hA0]
  have hNearSpend := hD1 hz
  rw [hz] at hBudget
  rw [hz, hC2] at hD2
  have hEq : q 1 = 0 ∧ d 1 = 0 ∧ ordinary = 6 := by omega
  have hNoUnique : (R.filter fun x => (N x).card = 1).card = 0 := by
    rw [← ordinaryUnique_card_sum, hSum (fun a => (U a).card)]
    change q 0 + q 1 + q 2 = 0
    omega
  have hAtLeast (x : Fin 67) (hx : x ∈ R) : 2 ≤ (N x).card := by
    obtain ⟨a, ha, hadj⟩ := hLocal.1 x (mem_residue.mp hx).1
    have hPos : 0 < (N x).card := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hadj⟩⟩
    have hNot : (N x).card ≠ 1 := fun h => (notMem_empty x)
      ((card_eq_zero.mp hNoUnique) ▸ mem_filter.mpr ⟨hx, h⟩)
    omega
  have hExact (x : Fin 67) (hx : x ∈ R) : (N x).card = 2 := by
    have hOff : 2 * (R.erase x).card ≤ ∑ y ∈ R.erase x, (N y).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := R.erase x) (fun y hy => hAtLeast y (mem_of_mem_erase hy))
    have hCount : (R.erase x).card = 2 := by rw [card_erase_of_mem hx, show R.card = 3 from hz]
    have hSplit : (∑ y ∈ R.erase x, (N y).card) + (N x).card = ordinary :=
      sum_erase_add R (fun y => (N y).card) hx
    have := hAtLeast x hx
    omega
  have hAtNear (x : Fin 67) (hx : x ∈ R) (a : Fin 67) (ha : a ∈ N x) : (P a).card = 1 := by
    obtain ⟨haI, hadj⟩ := mem_ordinaryNeighbors.mp ha
    have hNot0 : (P a).card ≠ 0 := fun h => (notMem_empty a) (hA0 ▸ mem_filter.mpr ⟨haI, h⟩)
    have hNot2 : (P a).card ≠ 2 := fun h =>
      (saturated_cross_and_no_ordinary hNo14 hI hSize haI h).2 x hx hadj
    have := hPBound a haI
    omega
  have hNearNo (a : Fin 67) (ha : a ∈ I) (hOne : (P a).card = 1)
      (x : Fin 67) (hx : x ∈ R) (p : Fin 67) (hp : p ∈ P a) : ¬ G.Adj x p := by
    intro hadj
    have hDa : C a ≤ d 1 := single_le_sum (fun b _ => Nat.zero_le (C b)) (mem_filter.mpr ⟨ha, hOne⟩)
    have hDx : ((P a).filter (G.Adj x)).card ≤ C a :=
      single_le_sum (fun b _ => Nat.zero_le (((P a).filter (G.Adj b)).card)) hx
    have hP : 0 < ((P a).filter (G.Adj x)).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hadj⟩⟩
    omega
  exact residue_triangle_equal_neighbors_absurd hG hNo14 hI hSize hClique hz hExact hAtNear hNearNo

end TwelveAnchorFloor

/-- No safe fourteen-set supplies the ordinary degree bound as well as
the private-group restrictions for the XII floor. -/
theorem effective_floor_at_local_twelve {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 12) :
    84 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  apply TwelveAnchorFloor.effective_floor hG hNo14 _ hI hLocal hSize
  intro v
  simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)

end Erdos151.Order67
