import Order67Generalisation12AggregateLuna
import Order67Generalisation12ActualLinkChild
import Order67Generalisation12ProfileBridge
import Order67Generalisation12CompactStages

/-! The actual saturated link and the compact profile are transferred on one retained set. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph LinkBounds
open scoped BigOperators Classical

/-- A saturated triangle-free link graph has a compact profile on the very same maximum
independent set. The joint inequality is deliberately kept in the form needed by the weighted
score: an actual residual edge count can be replaced by the profile tail only together with its
matching lower bound on total link edges. -/
theorem actual_link_same_retained_profile
    {n : Nat} (F : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hTriangle : F.CliqueFree 3)
    (hMaximal : ∀ F' : SimpleGraph (Fin n), F ≤ F' → F'.CliqueFree 3 → F' ≤ F)
    (A : Finset (Fin n)) (hIndependent : F.IsIndepSet A)
    (hMaximum : ∀ B : Finset (Fin n), F.IsIndepSet B → B.card ≤ A.card)
    (a c : Int) (ha : 0 ≤ a) (hac : a ≤ c) :
    ∃ low profileTail,
      G12.linkProfile n A.card = some (low, profileTail) ∧
      low ≤ F.edgeFinset.card ∧
      (F.induce ((univ \ A : Finset (Fin n)) : Set (Fin n))).edgeFinset.card + low ≤
        F.edgeFinset.card + profileTail ∧
      a * ((F.induce ((univ \ A : Finset (Fin n)) : Set (Fin n))).edgeFinset.card : Int) -
          c * (F.edgeFinset.card : Int) ≤
        a * (profileTail : Int) - c * (low : Int) := by
  classical
  obtain ⟨low, profileTail, hProfile, hLow, hJoint⟩ :=
    physical_link_profile F hn hTriangle hMaximal A hIndependent hMaximum
  refine ⟨low, profileTail, hProfile, hLow, hJoint, ?_⟩
  apply monotone_joint_link_term hLow
  · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hJoint
  · exact ha
  · exact hac

/-- The existential child constructor supplies the hypotheses for
`actual_link_same_retained_profile`; in particular the profile is computed from the same `A`
that defines the actual deletion child. -/
theorem actual_link_child_same_retained_profile
    {V : Type*} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
    (v : V) (h4 : L.graph.CliqueFree 4)
    (s : Nat) (hs : ∀ A, Safe L A → A.card ≤ s)
    (hh : 2 ≤ markedDegree L v) (a c : Int) (ha : 0 ≤ a) (hac : a ≤ c) :
    ∃ (e : Fin (markedDegree L v) ↪ V) (F : SimpleGraph (Fin (markedDegree L v)))
      (A : Finset (Fin (markedDegree L v))) (low profileTail : Nat),
      (∀ z, (markedGraph L).Adj v z ↔ ∃ i, e i = z) ∧
      L.graph.comap e ≤ F ∧ F.CliqueFree 3 ∧ F.IsIndepSet A ∧
      (∀ B : Finset (Fin (markedDegree L v)), F.IsIndepSet B → B.card ≤ A.card) ∧
      (L.graph.induce
         ((L.graph.neighborFinset v \ A.map e : Finset V) : Set V)).edgeFinset.card ≤
           (F.induce ((univ \ A : Finset (Fin (markedDegree L v))) : Set _)).edgeFinset.card ∧
      G12.linkProfile (markedDegree L v) A.card = some (low, profileTail) ∧
      low ≤ F.edgeFinset.card ∧
      (F.induce ((univ \ A : Finset (Fin (markedDegree L v))) : Set _)).edgeFinset.card + low ≤
        F.edgeFinset.card + profileTail ∧
      a * ((F.induce ((univ \ A : Finset (Fin (markedDegree L v))) : Set _)).edgeFinset.card : Int) -
          c * (F.edgeFinset.card : Int) ≤
        a * (profileTail : Int) - c * (low : Int) := by
  classical
  obtain ⟨e, F, A, hrow, hsub, hTriangle, hIndependent, hMaximum,
    hLedger, hActualTail, _hOrder, _hHigh, _hCap⟩ :=
      actual_link_child L v h4 s hs hh
  rcases hLedger with ⟨hkpos, hklt, hdelta, hTailBound, hMstar⟩
  let h := markedDegree L v
  let k := A.card
  let delta := (h - 2) / k + 1
  let low := max ((h * delta + 1) / 2)
      (max (k * delta) (min ((3 * h + 1) / 2) (h - 1 + (h - 2 - k) ^ 2)))
  let profileTail := low - k * delta
  have hkpos' : 0 < k := by omega
  have hdeltaEq : (h - 1 + (k - 1)) / k = delta := by
    rw [show h - 1 + (k - 1) = h - 2 + k by omega,
      Nat.add_div_right _ hkpos']
  have hdelta' : delta ≤ k := by
    simpa [h, k, delta, hdeltaEq] using hdelta
  have hTailBound' :
      (F.induce ((univ \ A : Finset (Fin h)) : Set (Fin h))).edgeFinset.card +
          k * delta ≤ F.edgeFinset.card := by
    simpa [h, k, hdeltaEq] using hTailBound
  have hLowLe : low ≤ F.edgeFinset.card := by
    simpa [h, k, delta, low, hdeltaEq] using hMstar
  have hMinPart : k * delta ≤ low := by
    dsimp [low]
    exact le_max_of_le_right (le_max_left _ _)
  have hDegreeCap := triangle_free_link_degrees F hTriangle hMaximum
  have hSumCap : 2 * F.edgeFinset.card ≤ h * k := by
    have hs' := sum_le_sum (s := univ) (f := fun x : Fin h => F.degree x)
      (g := fun _ => k) (fun x _ => hDegreeCap x)
    rw [F.sum_degrees_eq_twice_card_edges, sum_const, smul_eq_mul,
      card_univ, Fintype.card_fin] at hs'
    omega
  have hTwoLow : 2 * low ≤ h * k := by omega
  have hProfile : G12.linkProfile h k = some (low, profileTail) := by
    have hne : h ≠ 0 := by omega
    have hone : 1 ≤ k := by omega
    unfold G12.linkProfile
    rw [if_neg hne]
    rw [if_pos ⟨hone, hklt⟩]
    rw [if_pos ⟨hdelta', hTwoLow⟩]
  have hJoint :
      (F.induce ((univ \ A : Finset (Fin h)) : Set (Fin h))).edgeFinset.card + low ≤
        F.edgeFinset.card + profileTail := by
    dsimp [profileTail]
    omega
  have hScore := monotone_joint_link_term (a := a) (c := c)
    (w := (F.induce ((univ \ A : Finset (Fin h)) : Set (Fin h))).edgeFinset.card)
    (low := low) (m := F.edgeFinset.card) (tail := profileTail)
    hLowLe (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hJoint) ha hac
  exact ⟨e, F, A, low, profileTail, hrow, hsub, hTriangle, hIndependent,
    hMaximum, hActualTail, hProfile, hLowLe, hJoint, hScore⟩

/-- The compact table's selected-link term is bounded using the profile transfer above; no
independent choice of a link maximizer or retained set is introduced. -/

theorem compact_joint_link_term_of_actual_child
    {V : Type*} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
    (v : V) (h4 : L.graph.CliqueFree 4)
    (s : Nat) (hs : ∀ A, Safe L A → A.card ≤ s)
    (hh : 2 ≤ markedDegree L v) (a c : Int) (ha : 0 ≤ a) (hac : a ≤ c) :
    ∃ (e : Fin (markedDegree L v) ↪ V) (F : SimpleGraph (Fin (markedDegree L v)))
      (A : Finset (Fin (markedDegree L v))) (low profileTail : Nat),
      A.card < markedDegree L v ∧
      G12.linkProfile (markedDegree L v) A.card = some (low, profileTail) ∧
      a * ((F.induce ((univ \ A : Finset (Fin (markedDegree L v))) : Set _)).edgeFinset.card : Int) -
          c * (F.edgeFinset.card : Int) ≤
        a * (profileTail : Int) - c * (low : Int) := by
  obtain ⟨e, F, A, low, profileTail, _, _, _, hIndependent, hMaximum,
    _, hProfile, _, _, hScore⟩ :=
      actual_link_child_same_retained_profile L v h4 s hs hh a c ha hac
  have hStrict : A.card < markedDegree L v := by
    by_contra hnot
    have hcard : A.card ≤ markedDegree L v := by simpa using card_le_univ A
    have hEq : A.card = markedDegree L v := by omega
    have hne : markedDegree L v ≠ 0 := by omega
    simp [G12.linkProfile, hne, hEq] at hProfile
  exact ⟨e, F, A, low, profileTail, hStrict, hProfile, hScore⟩

/-- The residual edge count in the original graph for a selected root support. -/
def g12ResidualEdges {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    (v : V) (I : Finset V) : Nat :=
  (L.graph.induce ((L.graph.neighborFinset v \ I : Finset V) : Set V)).edgeFinset.card

/-- A per-root physical witness. For zero marked degree the bare neighborhood has no internal
edges; for marked degree at least two the data comes from the canonical actual child and its
same-retained-set compact profile. -/
def G12ActualRootData {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (v : V) (I : Finset V) (upper : Nat) : Prop :=
  (markedDegree L v = 0 ∧ I = ∅ ∧ upper = 0 ∧
    g12ResidualEdges L v I = 0 ∧
    G12.linkProfile (markedDegree L v) I.card = some (0, 0)) ∨
  ∃ (e : Fin (markedDegree L v) ↪ V) (F : SimpleGraph (Fin (markedDegree L v)))
    (A : Finset (Fin (markedDegree L v))) (low profileTail : Nat),
    2 ≤ markedDegree L v ∧
    (∀ z, (markedGraph L).Adj v z ↔ ∃ i, e i = z) ∧
    L.graph.comap e ≤ F ∧ F.CliqueFree 3 ∧ F.IsIndepSet A ∧
    (∀ B : Finset (Fin (markedDegree L v)), F.IsIndepSet B → B.card ≤ A.card) ∧
    I = A.map e ∧
    g12ResidualEdges L v I ≤
      (F.induce ((univ \ A : Finset (Fin (markedDegree L v))) : Set _)).edgeFinset.card ∧
    (F.induce ((univ \ A : Finset (Fin (markedDegree L v))) : Set _)).edgeFinset.card ≤ upper ∧
    G12.linkProfile (markedDegree L v) A.card = some (low, profileTail)

/-- The aggregate is now stated directly over per-root physical data. It derives the selected
neighbor and marked-edge conditions and the residual-link bound from the same retained sets that
carry the compact profiles. The child potential floor remains an explicit caller premise. -/
theorem sum_g12_root_score200_nonneg_of_actual_root_data
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj]
    (s : Nat) (hs : 5 ≤ s) (floor : Nat → Int) (linkUpper : V → Nat)
    (I : V → Finset V)
    (hActual : ∀ v, G12ActualRootData L v (I v) (linkUpper v))
    (hChildFloor : ∀ v,
      floor (rootDeletionVertices L.graph v (I v)).card ≤
        scaledPotential 100 31
          (induceLabelled L (rootDeletionVertices L.graph v (I v)))) :
    0 ≤ ∑ v : V, g12RootScore200 L s floor linkUpper I v := by
  classical
  have hSelectedNeighbor : ∀ v x, x ∈ I v → x ∈ L.graph.neighborFinset v := by
    intro v x hx
    rcases hActual v with ⟨hzero, hI, _, _, _⟩ | ⟨e, F, A, low, tail,
      hh, hrow, _, _, _, _, hI, _, _, _⟩
    · simp [hI] at hx
    · have hx' : x ∈ A.map e := by simpa [hI] using hx
      obtain ⟨i, hi, hxi⟩ := mem_map.mp hx'
      subst x
      have hAdj : (markedGraph L).Adj v (e i) := (hrow (e i)).mpr ⟨i, rfl⟩
      exact (L.graph.mem_neighborFinset v (e i)).mpr hAdj.1
  have hSelectedMarked : ∀ v x, x ∈ I v → (markedGraph L).Adj v x := by
    intro v x hx
    rcases hActual v with ⟨hzero, hI, _, _, _⟩ | ⟨e, F, A, low, tail,
      hh, hrow, _, _, _, _, hI, _, _, _⟩
    · simp [hI] at hx
    · have hx' : x ∈ A.map e := by simpa [hI] using hx
      obtain ⟨i, hi, hxi⟩ := mem_map.mp hx'
      subst x
      exact (hrow (e i)).mpr ⟨i, rfl⟩
  have hLink : ∀ v, g12ResidualEdges L v (I v) ≤ linkUpper v := by
    intro v
    rcases hActual v with ⟨_, _, hupper, hzeroTail, _⟩ |
      ⟨e, F, A, low, tail, hh, hrow, hsub, htri, hind, hmax, hI, hTail, hUpper, hProfile⟩
    · simpa [hupper] using hzeroTail
    · exact hTail.trans hUpper
  exact sum_g12_root_score200_nonneg L s hs floor linkUpper I
    hSelectedNeighbor hSelectedMarked hChildFloor (by
      intro v
      simpa [g12ResidualEdges] using hLink v)

#print axioms actual_link_same_retained_profile
#print axioms actual_link_child_same_retained_profile
#print axioms compact_joint_link_term_of_actual_child
#print axioms sum_g12_root_score200_nonneg_of_actual_root_data

end Erdos151.Order67.Generalisation12.Luna
