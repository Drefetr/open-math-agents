import JointPayment
import CoupledLoad

/-! Keep the credit and the inactive bill of the very same walk.
None of the bounds below optimises over a second choice of terminal set. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p a U : ℤ} {G : SimpleGraph (Fin n)} {F : Finset (Fin n)}

def bareLoss (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) :=
  mass (bare G) (activeSet G) - mass (bare G) (F ∩ activeSet G)

theorem bareLoss_nonneg (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) :
    0 ≤ bareLoss G F := by
  unfold bareLoss mass
  apply sub_nonneg.mpr
  exact (sum_le_sum fun x _ => into_mono _ inter_subset_right x).trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => into_nonneg ..))

theorem walk_load_split {j : ℕ} (w : Walk G j F p a)
    (bill : (∑ x ∈ univ \ F, inactiveAt G x) = U) :
    loadOn G univ (activeSet G) - loadOn G F (F ∩ activeSet G) = p + 2*a - U := by
  have split (P : Finset (Fin n)) (sub : univ \ activeSet G ⊆ P) :
      loadOn G P (univ \ activeSet G) + loadOn G P (P ∩ activeSet G) = residual G P := by
    have eq : univ \ activeSet G = P \ (P ∩ activeSet G) := by
      ext x
      constructor
      · intro h
        exact mem_sdiff.mpr ⟨sub h,fun i => (mem_sdiff.mp h).2 (mem_inter.mp i).2⟩
      · intro h
        exact mem_sdiff.mpr ⟨mem_univ _,fun i =>
          (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,i⟩)⟩
    rw [eq]
    unfold loadOn
    rw [sum_sdiff inter_subset_left]
    simp only [weighted, sum_add_distrib, ← mul_sum, mass, residual]
  have initial := split univ (subset_univ _)
  rw [univ_inter] at initial
  have final := split F (by
    intro x hx
    by_contra miss
    exact (mem_sdiff.mp hx).2 (walk_erased_sub w (mem_sdiff.mpr ⟨mem_univ _,miss⟩)))
  have eq : loadOn G (univ \ activeSet G) (univ \ F) = U := by
    rw [← bill]
    exact sum_congr rfl fun x _ => (inactiveAt_eq G x).symm
  rw [load_drop] at eq
  have := (accounting w).2.2.2
  omega

/-- The route and the terminal walk are indexed by the same remainder,
length and payment. The priceable pool includes the last deletion. -/
structure Ledger (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (k : ℕ) (p a U : ℤ) : Prop where
  walk : Walk G (k+1) F p a
  good : GraphColourable (restrict (markedGraph G) F)
  route : Route C q β G F univ k p
  bill : (∑ x ∈ univ \ F, inactiveAt G x) = U

theorem Ledger.pool (l : Ledger C q β G F k p a U) : Pool G F k U := by
  refine ⟨by rw [root_live]; exact walk_erased_sub l.walk,?_,l.bill.le⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have := (accounting l.walk).1
  omega

theorem Ledger.width (l : Ledger C q β G F k p a U) :
    graphWidth G - residual G F = p + 2*a := by
  have h := (accounting l.walk).2.2.2
  rw [residual_root_eq_graphWidth] at h
  omega

theorem Ledger.mean (l : Ledger C q β G F k p a U)
    (hq : 2 ≤ q) (hb : 8 ≤ β) (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q) :
    routeMean C q β (supportSize G) k ≤ ((k:ℤ)+q) *
      (3*(p+2*a) - 4*U - 32*((k:ℤ)+1) - 4*bareLoss G F) +
      2*((k:ℤ)+1)*reserve C G univ := by
  refine (l.route.mean hq hb h4 cap fl).trans_eq ?_
  congr 2
  unfold bareLoss
  have := walk_load_split l.walk l.bill
  have := l.width
  omega

theorem Ledger.excess (l : Ledger C q β G F k p a U) {m : ℕ → ℤ}
    (h4 : G.CliqueFree 4)
    (floor : Along C q β G F k (fun P x => m (univ \ P).card ≤ extraAt G P x)) :
    16*((k:ℤ)+1) + 2*(∑ i ∈ range k, m i) + 2*bareLoss G F ≤ p + 2*a - 2*U := by
  unfold bareLoss
  have := walk_load_split l.walk l.bill
  have := l.width
  have := l.route.coupled_excess (m := m) h4 floor
  omega

/-- A root maximum is paid in full on any nonempty nonterminal prefix. -/
theorem Ledger.first_excess (l : Ledger C q β G F k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (pos : 0 < k)
    {y : Fin n} (hy : y ∈ liveSet G univ) {m : ℤ}
    (hit : adaptiveScore C G univ y ≤ -m) :
    16*((k:ℤ)+1) + 2*m ≤ p + 2*a - 2*U := by
  let f : ℕ → ℤ := fun i => if i = 0 then m else 0
  have floor : Along C q β G F k (fun P x => f (univ \ P).card ≤ extraAt G P x) := by
    refine ⟨fun _ => True,trivial,?_⟩
    intro P t x b next card _ hx least
    refine ⟨?_,trivial⟩
    obtain ⟨nn,lim⟩ := deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
    dsimp [f]
    split
    · next zero =>
        have eq : P = univ := by
          apply eq_univ_of_forall
          intro v
          by_contra miss
          exact (card_ne_zero_of_mem (mem_sdiff.mpr ⟨mem_univ _,miss⟩)) zero
        subst P
        have sel := (least y hy).trans hit
        unfold adaptiveScore gapAt shortfall at sel
        omega
    · exact nn
  have sum : (∑ i ∈ range k, f i) = m := by simp [f,pos]
  have paid := l.excess (m := f) h4 floor
  rw [sum] at paid
  have := bareLoss_nonneg G F
  omega

#print axioms walk_load_split
#print axioms Ledger.pool
#print axioms Ledger.mean
#print axioms Ledger.excess
#print axioms Ledger.first_excess
end
end Erdos151.Adaptive
