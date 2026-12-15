import Order67Generalisation12SharedRoot
import Order67Generalisation12RawScan
import Order67Generalisation12ChargeGeneral

/-! The same physical link is charged in both sums. Only the total contact
count is used, so no local contact legality or high-pair correction is needed. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph LinkBounds G12
open scoped Classical
noncomputable section

def ChildClass {V : Type} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj] (s : Nat) : Prop :=
  L.graph.CliqueFree 4 ∧ (∀ T, Safe L T → T.card ≤ s) ∧ highCount L ≤ 13 ∧
    ∀ v, L.forbidden.degree v ≤ 10

def Ceiling (s q : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj],
    ChildClass L s → Fintype.card V ≤ q

def WeightedRows (P : Stage) (qmin qmax : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj],
    ChildClass L (P.s - 1) → qmin ≤ Fintype.card V → Fintype.card V ≤ qmax →
    (Fintype.card V = qmin → highCount L ≤ 12) →
    rawFloor P (Fintype.card V) ≤ scaledPotential 100 31 L

variable {n : Nat} (P : Stage) (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v P.s)

def rawCharge (v : Fin n) : Nat :=
  (G.degree v - 1) * bareDegree G v +
    ((markedNbrs G v).card.choose 2 - (X v).link.edgeFinset.card)

def localCharge (v : Fin n) : Int :=
  2 * (rawCharge P G X v : Int) - contactFloor P (G.degree v) (bareDegree G v)

theorem total_charge_nonneg (hn : P.n = n) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ P.s) :
    0 ≤ ∑ v, localCharge P G X v := by
  let D := fun v => contactFloor P (G.degree v) (bareDegree G v)
  have h := contact_floor_sum_le G univ D
    (fun v _ => contactFloor_le_lambdaSum_stage P hn G v h4 cap)
  have clip : contactLambdaSum2 G univ ≤
      ∑ p ∈ clipPairs G univ, (2 * contactB G p.1 p.2 + contactU G p.1 p.2) :=
    sum_le_sum fun _ _ => contactLambda2_le _ _
  have raw : (∑ v, D v) ≤ 2 * ∑ v, rawCharge P G X v :=
    h.trans (clip.trans (raw_all_le G (fun y => (X y).link)
      (fun y => (X y).tri.comap (X y).iso.toCopy.isContained) (fun y => (X y).extendsG)))
  unfold localCharge
  rw [sum_sub_distrib, ← mul_sum, sub_nonneg]
  exact_mod_cast raw

def deletionScore :=
  g12RootScore200 (labelOriginal G) P.s (rawFloor P) (fun v => (X v).w) (fun v => (X v).I)

theorem local_score_le (hn : P.n = n) (ha : 0 ≤ P.a) (hac : 138 * P.a ≤ 200 * P.c)
    (v : Fin n) :
    P.a * deletionScore P G X v + 100 * P.c * localCharge P G X v ≤
      rawScore P (G.degree v) (bareDegree G v) (X v).I.card (X v).low (X v).tail := by
  have h := monotone_joint_link_term (a := 138 * P.a) (c := 200 * P.c)
    (X v).lower (X v).joint (by omega) hac
  have part := original_partition G v
  have hdeg : G.degree v - bareDegree G v = (markedNbrs G v).card := by omega
  have edges := card_edgeFinset_add_card_compl_edgeFinset (X v).link
  rw [Fintype.card_coe] at edges
  have le : (X v).link.edgeFinset.card ≤ (markedNbrs G v).card.choose 2 := by omega
  have db : (((G.degree v - 1) * bareDegree G v : Nat) : Int) =
      ((G.degree v : Int) - 1) * bareDegree G v := by
    by_cases hd : G.degree v = 0
    · simp [show bareDegree G v = 0 by omega]
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ G.degree v),Nat.cast_one]
  have proj : (labelOriginal G).graph.degree v = G.degree v := rfl
  unfold deletionScore g12RootScore200 g12Cost100 scaledDegreeDeficit localCharge rawCharge rawScore
  simp only [proj, show (labelOriginal G).graph = G from rfl, Fintype.card_fin, marked_original_card, (X v).order_eq, hn, hdeg,
    Nat.cast_add, db, Nat.cast_sub le, Nat.cast_ofNat]
  linarith! only [h]

set_option maxHeartbeats 2000000 in
theorem physical_exclusion (hn : P.n = n) (hs : 5 ≤ P.s) (ha : 0 ≤ P.a)
    (hac : 138 * P.a ≤ 200 * P.c)
    (qmin qmax : Nat) (lo hi : Int)
    (scan : ∀ {d b k m w : Nat}, d ≤ P.s → b ≤ d → b ≤ 10 → k ≤ d-b →
      linkProfile (d-b) k = some (m,w) → P.n-1-d+k ≤ qmax →
      qmin ≤ P.n-1-d+k ∧ (P.n-1-d+k = qmin → 6 ≤ b) ∧
        rawScore P d b k m w ≤ if 6 ≤ b then hi else lo)
    (neg : ∀ H : Nat, H ≤ 13 → (n : Int)*lo + (H : Int)*(hi-lo) < 0)
    (ceiling : Ceiling (P.s-1) qmax ∨ qmax = n-1) (floors : WeightedRows P qmin qmax)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ P.s)
    (hc : Erdos151.Order67.highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False := by
  let X := fun v => Classical.choice (shared_root_exists G v P.s h4 cap)
  let R := fun v => rootDeletionVertices G v (X v).I
  let L := labelOriginal G
  let J := fun v => induceLabelled L (R v)
  have rows (v : Fin n) : rawFloor P (R v).card ≤ scaledPotential 100 31 (J v) ∧
      rawScore P (G.degree v) (bareDegree G v) (X v).I.card (X v).low (X v).tail ≤
        if 6 ≤ bareDegree G v then hi else lo := by
    have budget := (X v).budget
    change highCount (J v) + _ + _ ≤ _ at budget
    have cls : ChildClass (J v) (P.s-1) := by
      refine ⟨?_,fun T ht => ?_,by omega,fun x => ?_⟩
      · exact (G.cliqueFree_induce_iff _ _).mpr (fun t _ => h4 t)
      · have := (X v).drop T ht
        omega
      · exact (forbidden_degree_le_of_induce L (R v) x).trans
          (by rw [show L = labelOriginal G from rfl,forbidden_degree_of_original]; exact hb _)
    have eq : Fintype.card {x // x ∈ R v} = P.n - 1 - G.degree v + (X v).I.card := by
      rw [Fintype.card_coe, hn]
      exact (X v).order_eq
    have hd : G.degree v ≤ P.s := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have part := original_partition G v
    have hk : (X v).I.card ≤ G.degree v - bareDegree G v := by
      rw [(X v).image_eq,card_map]
      have hk := card_le_univ (X v).A
      rw [Fintype.card_fin] at hk
      have he := marked_original_card G v
      omega
    have up : Fintype.card {x // x ∈ R v} ≤ qmax := by
      rcases ceiling with bound | hmax
      · exact bound (J v) cls
      · rw [Fintype.card_coe,hmax]
        have hcard := card_le_univ (G.neighborFinset v)
        rw [card_neighborFinset_eq_degree, Fintype.card_fin] at hcard
        have hlt := G.degree_lt_card_verts v
        rw [Fintype.card_fin] at hlt
        rw [show (R v).card = n-1-G.degree v+(X v).I.card from (X v).order_eq]
        omega
    obtain ⟨low,high,bound⟩ := scan hd (by omega : bareDegree G v ≤ G.degree v)
      (hb v) hk (X v).lookup (eq ▸ up)
    refine ⟨?_,bound⟩
    have h := floors (J v) cls (eq.symm ▸ low) up (by
      intro he
      rw [if_pos (high (eq.symm.trans he))] at budget
      omega)
    simpa only [Fintype.card_coe] using h
  have hr : 0 ≤ ∑ v, deletionScore P G X v :=
    sum_g12_root_score200_nonneg L P.s hs (rawFloor P) (fun v => (X v).w)
      (fun v => (X v).I)
      (fun v x hx => (G.mem_neighborFinset v x).mpr ((X v).selected x hx).1)
      (fun v => (X v).selected) (fun v => (rows v).1) (fun v => (X v).residual)
  have pos := add_nonneg (mul_nonneg ha hr)
    (mul_nonneg (show 0 ≤ 100 * P.c by omega) (total_charge_nonneg P G X hn h4 cap))
  rw [mul_sum, mul_sum, ← sum_add_distrib] at pos
  have bound : 0 ≤ ∑ v : Fin n, (lo + if 6 ≤ bareDegree G v then hi-lo else 0) := by
    refine pos.trans (sum_le_sum fun v _ => ?_)
    exact (local_score_le P G X hn ha hac v).trans ((rows v).2.trans (by split <;> omega))
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at bound
  exact (not_le_of_gt (neg _ hc)) bound

#print axioms total_charge_nonneg
#print axioms local_score_le
#print axioms physical_exclusion
end
end Erdos151.Order67.Generalisation12.Luna
