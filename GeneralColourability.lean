import Order67Reduction
import GeneralContactEstimates
import Mathlib

/-! # Parametric colourability, safe-set cap equivalence, and exclusion

This module formalizes the n-parametric versions of the order-67 threshold
bridge:

* a good edge-colouring of the nonbare/marked edges produces a triangle-free
  comparison graph, hence by the definition of `Erdos151.H n` a safe set of
  cardinality `Erdos151.H n` (`safe_of_colourable`);
* the safe-set cardinality cap is equivalent to the absence of a safe set
  larger than the cap (`cap_iff_no_largeSafe`), with the exact finitary form
  used by the order-67 adapters;
* capped noncolourable hosts are excluded by an explicit `NoObstruction n`
  interface (`close_of_noObstruction`), and a capped noncolourable host
  contradicts an exclusion hypothesis (`safe_of_exclusion`).

The genuinely open combinatorial exclusion remains an explicit hypothesis,
never a global axiom.
-/

namespace Erdos151.General

open Finset SimpleGraph
open Erdos151.GeneralContactEstimates
open scoped Classical

/-- The marked (nonbare) graph: an edge is marked when it lies in an ambient
triangle.  This is the parametric version of `Residual.nonbareGraph` on the
identity embedding. -/
def markedGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ∃ w : Fin n, G.Adj w u ∧ G.Adj w v
  symm.symm := by
    rintro u v ⟨huv, w, hwu, hwv⟩
    exact ⟨huv.symm, w, hwv, hwu⟩
  loopless.irrefl := fun u h => G.irrefl h.1

/-- A symmetric two-colouring of the edges of `H` with no monochromatic
triangle.  This matches `RootedColoring.GoodEdgeColoring`. -/
def GoodColouring {n : ℕ} (H : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) : Prop :=
  (∀ a b, c a b = c b a) ∧
    ∀ a b e, H.Adj a b → H.Adj b e → H.Adj e a →
      ¬ (c a b = c b e ∧ c b e = c e a)

/-- Parametric colourability of the marked graph.  For `n = 67` this is the
order-67 `Threshold.Colourable` predicate. -/
def Colourable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c, GoodColouring (markedGraph G) c

/-- The comparison graph associated with a good colouring.  It keeps every
ambient bare edge and one colour (`keep`) of every marked edge. -/
def comparisonGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hsymm : ∀ a b, c a b = c b a) (keep : Bool) :
    SimpleGraph (Fin n) where
  Adj u v := graphBare G u v ∨ ((markedGraph G).Adj u v ∧ c u v = keep)
  symm.symm := by
    rintro u v (hb | ⟨hm, hc⟩)
    · exact Or.inl (graphBare_symm G hb)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hm with ⟨huv, w, hwu, hwv⟩
        exact ⟨huv.symm, w, hwv, hwu⟩
      · exact (hsymm u v).symm.trans hc
  loopless.irrefl := fun u h => by
    rcases h with hb | ⟨hm, _⟩
    · exact G.irrefl hb.1
    · exact G.irrefl hm.1

@[simp] theorem comparisonGraph_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hsymm : ∀ a b, c a b = c b a) (keep : Bool)
    {u v : Fin n} :
    (comparisonGraph G c hsymm keep).Adj u v ↔
      graphBare G u v ∨ ((markedGraph G).Adj u v ∧ c u v = keep) :=
  Iff.rfl

private theorem bool_eq_of_ne_keep {a b keep : Bool}
    (ha : a ≠ keep) (hb : b ≠ keep) : a = b := by
  cases keep <;> cases a <;> cases b <;> simp_all

/-- Every comparison graph is triangle-free. -/
theorem comparisonGraph_cliqueFree {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hg : GoodColouring (markedGraph G) c)
    (keep : Bool) :
    (comparisonGraph G c hg.1 keep).CliqueFree 3 := by
  classical
  intro T hT
  obtain ⟨a, b, e, hab, hae, hbe, _⟩ := SimpleGraph.is3Clique_iff.mp hT
  have toG : ∀ {x y : Fin n},
      (comparisonGraph G c hg.1 keep).Adj x y → G.Adj x y := by
    intro x y h
    rcases h with hbare | ⟨hm, _⟩
    · exact hbare.1
    · exact hm.1
  have marked_ab : (markedGraph G).Adj a b ∧ c a b = keep := by
    rcases hab with hbare | hm
    · have haeG := toG hae
      have hbeG := toG hbe
      exact (hbare.2 ⟨e, haeG.symm, hbeG.symm⟩).elim
    · exact hm
  have marked_ae : (markedGraph G).Adj a e ∧ c a e = keep := by
    rcases hae with hbare | hm
    · have habG := toG hab
      have hbeG := toG hbe
      exact (hbare.2 ⟨b, habG.symm, hbeG⟩).elim
    · exact hm
  have marked_be : (markedGraph G).Adj b e ∧ c b e = keep := by
    rcases hbe with hbare | hm
    · have habG := toG hab
      have haeG := toG hae
      exact (hbare.2 ⟨a, habG, haeG⟩).elim
    · exact hm
  have h1 : c a b = c b e :=
    marked_ab.2.trans marked_be.2.symm
  have h2 : c b e = c e a := by
    have hea : c e a = keep := (hg.1 e a).trans marked_ae.2
    exact marked_be.2.trans hea.symm
  exact hg.2 a b e marked_ab.1 marked_be.1 marked_ae.1.symm ⟨h1, h2⟩

/-- An independent set in a comparison graph is safe in the ambient graph. -/
theorem comparisonGraph_indep_safe {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hg : GoodColouring (markedGraph G) c)
    (keep : Bool) (S : Finset (Fin n))
    (hS : (comparisonGraph G c hg.1 keep).IsIndepSet (S : Set (Fin n))) :
    Erdos151.Order67.Safe G S := by
  classical
  constructor
  · intro a ha b hb e he htri
    rcases htri with ⟨habG, haeG, hbeG⟩
    have marked_ab : (markedGraph G).Adj a b :=
      ⟨habG, e, haeG.symm, hbeG.symm⟩
    have marked_be : (markedGraph G).Adj b e :=
      ⟨hbeG, a, habG, haeG⟩
    have marked_ea : (markedGraph G).Adj e a :=
      ⟨haeG.symm, b, hbeG, habG.symm⟩
    have ne_ab : a ≠ b := habG.ne
    have ne_be : b ≠ e := hbeG.ne
    have ne_ea : e ≠ a := haeG.symm.ne
    have hne_ab : c a b ≠ keep := by
      intro hc
      exact hS ha hb ne_ab (Or.inr ⟨marked_ab, hc⟩)
    have hne_be : c b e ≠ keep := by
      intro hc
      exact hS hb he ne_be (Or.inr ⟨marked_be, hc⟩)
    have hne_ea : c e a ≠ keep := by
      intro hc
      exact hS he ha ne_ea (Or.inr ⟨marked_ea, hc⟩)
    have h1 : c a b = c b e := bool_eq_of_ne_keep hne_ab hne_be
    have h2 : c b e = c e a := bool_eq_of_ne_keep hne_be hne_ea
    exact hg.2 a b e marked_ab marked_be marked_ea ⟨h1, h2⟩
  · intro a ha b hb hbare
    exact hS ha hb hbare.1.ne (Or.inl hbare)

/-- Attainment for the definition of the Ramsey size `Erdos151.H n`. -/
theorem exists_indep_H (n : ℕ) (G : SimpleGraph (Fin n)) (h3 : G.CliqueFree 3) :
    ∃ S, G.IsNIndepSet (Erdos151.H n) S := by
  classical
  let sizes : Set ℕ :=
    {k | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s}
  have hnon : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro F _
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk G h3
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnon.csSup_mem hfin
  exact hmem G h3

/-- The Ramsey size is bounded by the graph order. -/
theorem H_le_general (n : ℕ) : Erdos151.H n ≤ n := by
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨S, hS⟩ := hk ⊥ (cliqueFree_bot (by decide : 2 ≤ 3))
    simpa [hS.card_eq] using Finset.card_le_univ S

/-- Colourable-to-safe-set bridge.  This is the n-parametric version of
`Threshold.safe_of_colourable`. -/
theorem safe_of_colourable {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : Colourable G) :
    ∃ S, S.card = Erdos151.H n ∧ Erdos151.Order67.Safe G S := by
  obtain ⟨c, hg⟩ := hc
  let F := comparisonGraph G c hg.1 true
  have hF : F.CliqueFree 3 := comparisonGraph_cliqueFree G c hg true
  obtain ⟨S, hS⟩ := exists_indep_H n F hF
  exact ⟨S, hS.card_eq,
    comparisonGraph_indep_safe G c hg true S hS.isIndepSet⟩

/- ## Safe-set cardinality cap equivalence -/

/-- The vertex-predicate safe-set condition agrees with the finset safe-set
condition used in `Erdos151.Order67.Safe`. -/
theorem graphSafe_iff_order67Safe {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    Erdos151.GeneralContactEstimates.graphSafe G (fun x => x ∈ S) ↔
      Erdos151.Order67.Safe G S := by
  constructor
  · intro h
    constructor
    · intro a ha b hb e he htri
      rcases htri with ⟨hab, hae, hbe⟩
      apply h.1 a ha b hb e he
      exact ⟨hab, hbe, hae.symm⟩
    · intro a ha b hb hbare
      exact h.2 a ha b hb hbare
  · intro h
    constructor
    · intro a ha b hb e he htri
      rcases htri with ⟨hab, hbe, hea⟩
      apply h.1 a ha b hb e he
      exact ⟨hab, hea.symm, hbe⟩
    · intro a ha b hb hbare
      exact h.2 a ha b hb hbare

/-- The `gcount` of a finset-membership predicate is the finset cardinality. -/
theorem gcount_mem_eq_card {n : ℕ} (S : Finset (Fin n)) :
    Erdos151.GeneralContactEstimates.gcount (fun x : Fin n => x ∈ S) = S.card := by
  unfold Erdos151.GeneralContactEstimates.gcount
    Erdos151.GeneralContactEstimates.graphSupport
  congr 1
  ext x
  simp

/-- The predicate-indexed cap is equivalent to the finset-cardinality cap on
`Erdos151.Order67.Safe`. -/
theorem graphCap_iff_order67Cap {n : ℕ} (G : SimpleGraph (Fin n)) (C : ℕ) :
    Erdos151.GeneralContactEstimates.graphCap G C ↔
      ∀ S : Finset (Fin n), Erdos151.Order67.Safe G S → S.card ≤ C := by
  constructor
  · intro cap S hs
    have h := cap (fun x => x ∈ S) ((graphSafe_iff_order67Safe G S).mpr hs)
    simpa [gcount_mem_eq_card] using h
  · intro cap A hA
    let S : Finset (Fin n) := Finset.univ.filter A
    have hS : Erdos151.Order67.Safe G S := by
      apply (graphSafe_iff_order67Safe G S).mp
      have hcongr : (fun x : Fin n => x ∈ S) = A := by
        funext x
        simp [S]
      simpa [hcongr] using hA
    have hle := cap S hS
    simpa [S, Erdos151.GeneralContactEstimates.gcount,
      Erdos151.GeneralContactEstimates.graphSupport] using hle

/-- Parametric cap equivalence: a safe-set cap is equivalent to the absence of
a safe set larger than the cap. -/
theorem cap_iff_no_largeSafe {n : ℕ} (G : SimpleGraph (Fin n)) (C : ℕ) :
    Erdos151.GeneralContactEstimates.graphCap G C ↔
      ¬ ∃ S : Finset (Fin n), Erdos151.Order67.Safe G S ∧ C < S.card := by
  rw [graphCap_iff_order67Cap]
  constructor
  · intro h ⟨S, hs, hgt⟩
    exact not_lt_of_ge (h S hs) hgt
  · intro h S hs
    exact Nat.le_of_not_lt fun hlt => h ⟨S, hs, hlt⟩

/-- Exact order-67 form of the cap equivalence, matching the adapter theorem
`Adapters.cap_iff_no_fourteen`. -/
theorem cap_iff_no_fourteen_at_67 (G : SimpleGraph (Fin 67)) :
    Erdos151.GeneralContactEstimates.graphCap G 13 ↔
      ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  have h := cap_iff_no_largeSafe G 13
  constructor
  · intro hcap
    rw [h] at hcap
    rintro ⟨S, hcard, hs⟩
    exact hcap ⟨S, hs, by omega⟩
  · intro hno
    rw [h]
    rintro ⟨S, hs, hgt⟩
    exact hno ⟨S, by omega, hs⟩

/- ## Capped noncolourable exclusion interface -/

/-- A capped host at the Ramsey threshold: the cap `H n - 1` is meaningful
only when `H n > 0`, which is recorded explicitly. -/
def GeneralCapped {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  0 < Erdos151.H n ∧
    Erdos151.GeneralContactEstimates.graphCap G (Erdos151.H n - 1)

/-- Parametric capped noncolourable exclusion hypothesis.  For `n = 67` this
is the interface of `Threshold.NoObstruction`: no `K₄`-free host can be
simultaneously capped, noncolourable, and an obstruction. -/
def NoObstruction (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → GeneralCapped G →
    ¬ Colourable G → False

/-- A cap on safe sets of size at most `H n - 1` rules out colourability. -/
theorem not_colourable_of_cap {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpos : 0 < Erdos151.H n)
    (cap : Erdos151.GeneralContactEstimates.graphCap G (Erdos151.H n - 1)) :
    ¬ Colourable G := by
  intro hc
  obtain ⟨S, hcard, hs⟩ := safe_of_colourable hc
  have hle : S.card ≤ Erdos151.H n - 1 :=
    (graphCap_iff_order67Cap G (Erdos151.H n - 1)).mp cap S hs
  omega

/-- The empty set is safe. -/
theorem empty_safe {n : ℕ} (G : SimpleGraph (Fin n)) :
    Erdos151.Order67.Safe G ∅ := by
  simp [Erdos151.Order67.Safe]

/-- Capped noncolourable exclusion in the form of
`Threshold.safe_fourteen_of_exclusion`: if every capped noncolourable host
contradicts the supplied exclusion function, then a safe set of cardinality at
least `H n` exists. -/
theorem safe_of_exclusion {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (close : G.CliqueFree 4 → GeneralCapped G → ¬ Colourable G → False) :
    ∃ S, Erdos151.H n ≤ S.card ∧ Erdos151.Order67.Safe G S := by
  by_cases hzero : Erdos151.H n = 0
  · exact ⟨∅, by simp [hzero], empty_safe G⟩
  have hpos : 0 < Erdos151.H n := Nat.pos_of_ne_zero hzero
  by_contra hno
  have hcap : Erdos151.GeneralContactEstimates.graphCap G (Erdos151.H n - 1) := by
    rw [graphCap_iff_order67Cap]
    intro S hs
    have hlt : ¬ Erdos151.H n ≤ S.card :=
      fun hle => hno ⟨S, hle, hs⟩
    omega
  have capped : GeneralCapped G := ⟨hpos, hcap⟩
  exact close h4 capped (not_colourable_of_cap hpos hcap)

/-- A `NoObstruction` hypothesis gives the capped noncolourable exclusion
function consumed by `safe_of_exclusion`; this is the parametric form of
`Threshold.close_of_noObstruction`. -/
theorem close_of_noObstruction {n : ℕ} {G : SimpleGraph (Fin n)}
    (exclude : NoObstruction n) (h4 : G.CliqueFree 4)
    (cap : GeneralCapped G) (bad : ¬ Colourable G) : False :=
  exclude G h4 cap bad

/-- Build a `NoObstruction` hypothesis from a safe-set bound. -/
theorem noObstruction_of_safe_bound {n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ S, Erdos151.H n ≤ S.card ∧ Erdos151.Order67.Safe G S) :
    NoObstruction n := by
  intro G h4 cap bad
  obtain ⟨S, hle, hs⟩ := h G h4
  have hcard : S.card ≤ Erdos151.H n - 1 :=
    (graphCap_iff_order67Cap G (Erdos151.H n - 1)).mp cap.2 S hs
  have hpos : 0 < Erdos151.H n := cap.1
  have hlt : S.card < Erdos151.H n := by omega
  omega

/-- Build a `NoObstruction` hypothesis from the clique-transversal bound. -/
theorem noObstruction_of_transversal_bound {n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    NoObstruction n := by
  apply noObstruction_of_safe_bound
  intro G h4
  exact (Erdos151.Order67.exists_safe_iff_transversal_le h4
    (H_le_general n)).mpr (h G h4)

end Erdos151.General
