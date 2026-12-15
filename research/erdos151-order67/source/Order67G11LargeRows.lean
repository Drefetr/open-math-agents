import Order67G11LargeCheck
import Order67G11LiftRows

/-! The population comparison charges every active vertex of a single
critical core, with a parameter for its proved minimum size. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna RootedColoring
open scoped Classical

variable {M : Nat}
section
variable {p : Table} {a : Dual} {H D s n j : Nat}

set_option maxHeartbeats 1800000 in
theorem large_population_bound (d b k m y : Fin n → Nat) (P : Int)
    (high : (univ.filter fun v => 6 ≤ b v).card ≤ H)
    (core : (M : Int) * (a.core : Int) ≤
      ((univ.filter fun v => 8 ≤ d v - b v).card : Int) * a.core)
    (charge : 0 ≤ ∑ v, chargeBound s n (d v) (b v) (m v))
    (balance : (∑ v, (k v : Int)) = ∑ v, (y v : Int))
    (del : 0 ≤ ∑ v, deletionTerm n (d v) (d v-b v) (k v) (tailBound (d v-b v) (k v))
      (y v) p.j (p.price (n-1-d v+k v)))
    (degree : (∑ v, (100*(d v : Int) - j*Int.ofNat (d v-b v))) = 2*P)
    (scores : ∀ v, score p a s n (d v) (b v) (k v) (m v) (y v) ≤ rhs a j (d v) (b v)) :
    largeTotal M a H n ≤ 2 * a.scale * P := by
  have h := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ => scores v
  unfold score rhs at h
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have hH := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr high) (Int.natCast_nonneg a.high)
  have hC := mul_nonneg (Int.natCast_nonneg a.charge) charge
  have hD := mul_nonneg (Int.natCast_nonneg a.deletion) del
  simp only [sum_sub_distrib,← mul_sum] at degree
  rw [degree,balance,sub_self,mul_zero,add_zero] at h
  unfold largeTotal
  linarith only [h,core,hH,hC,hD]

theorem large_checkTotal_sound {goal : Option Nat} {P : Int}
    (ok : large_checkTotal M a H n goal = true) (bound : largeTotal M a H n ≤ 2 * a.scale * P) :
    ∃ r : Nat, goal = some r ∧ (r : Int) ≤ P := by
  cases goal with
  | none =>
    simp only [large_checkTotal,decide_eq_true_eq] at ok
    rw [ok.1] at bound
    simp only [Nat.cast_zero,mul_zero,zero_mul] at bound
    exact (not_lt.mpr bound ok.2).elim
  | some r =>
    refine ⟨r,rfl,?_⟩
    simp only [large_checkTotal,decide_eq_true_eq] at ok
    by_contra! h
    have bad := mul_le_mul_of_nonneg_left (by omega : P ≤ (r : Int)-1)
      (show (0 : Int) ≤ 2 * a.scale by omega)
    exact (not_lt.mpr (bound.trans bad)) ok

variable (G : SimpleGraph (Fin n))

theorem large_physical_bound (hs : s ≤ 13) (hu : p.j ≤ 100) (prev : p.Sound H D (s-1))
    (scan : scanDual p a D s n j = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D)
    (core : M ≤ (univ.filter fun v => 8 ≤ G.degree v - bareDegree G v).card) :
    largeTotal M a H n ≤ 2 * a.scale * scaledPotential 100 j (labelOriginal G) := by
  obtain ⟨X⟩ := (show Nonempty (∀ v, SharedRoot G v s) from
    ⟨fun v => Classical.choice (shared_root_exists G v s h4 cap)⟩)
  refine large_population_bound (p := p) (a := a) (j := j) (s := s) (H := H) (n := n)
    (fun v => G.degree v) (bareDegree G)
    (fun v => (X v).I.card) (fun v => (X v).low) (received (fun v => (X v).I))
    (scaledPotential 100 j (labelOriginal G)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hH
  · exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr core) (Int.natCast_nonneg _)
  · exact charge_bound_sum G X hs h4 cap
  · exact sum_received (fun v => (X v).I)
  · exact physical_deletion G X hu prev h4 hH hD
  · exact degree_identity G j
  · intro v
    have hd : G.degree v ≤ s := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    have part := original_partition G v
    exact score_le scan hd (by omega : bareDegree G v ≤ G.degree v) (hD v) (retention_le G X v)
      (count_le G X v) (retained_ge_four (X v)) (X v).lookup (child_price G X prev h4 hH hD v).1

end

theorem large_checked_row_sound {H D s n j : Nat} {p : Table} {a : Dual} {goal : Option Nat}
    (size : ∀ {n} (G Q : SimpleGraph (Fin n)), G11Core.Critical G Q → M ≤ (G11Core.active Q).card)
    (prev : p.Sound H D (s-1)) (hu : p.j ≤ 100) (hj : j ≤ 50) (hs : s ≤ 13)
    (ok : large_checkRow M p a H D s n j goal = true) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D) :
    ∃ r : Nat, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j (labelOriginal G) := by
  simp only [large_checkRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  by_cases good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c
  · exact lifted_checkColour_sound G h4 cap hH hD hs hj ok.1 good
  obtain ⟨Q,core⟩ := G11Core.exists_critical G h4 good
  obtain ⟨v,_,high⟩ := core.large
  have hv := high.trans (core.degree_le v)
  have popsize : M ≤ (univ.filter fun w => 8 ≤ G.degree w - bareDegree G w).card := by
    refine (size G Q core).trans (card_le_card ?_)
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(core.positive w hw).trans (core.degree_le w)⟩
  have hd : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨pop,scan⟩ := ok.2.resolve_left (by omega)
  exact large_checkTotal_sound pop (large_physical_bound G hs hu prev scan h4 cap hH hD popsize)

/-- One induction step. The predecessor is a theorem on all labelled graphs,
so each application sees its own physical child without recomputing labels. -/
theorem large_checked_table_sound {H D s : Nat} {p T : Table} {duals : List Dual}
    (size : ∀ {n} (G Q : SimpleGraph (Fin n)), G11Core.Critical G Q → M ≤ (G11Core.active Q).card)
    (prev : p.Sound H D (s-1)) (ok : large_checkTable M p T H D s duals = true) :
    T.Sound H D s := by
  obtain ⟨hu,hj,hs,len⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  apply table_of_rows hj len
  intro i hi
  obtain ⟨a,ha⟩ := large_row_of_check ok i hi
  exact large_checked_row_sound size prev hu hj hs ha

#print axioms large_checked_row_sound
#print axioms large_checked_table_sound
end Erdos151.Order67.G11
