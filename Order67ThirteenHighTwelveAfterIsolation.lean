import Order67ThirteenHighTwelveNoPMarked

/-! Graph-level isolation and grade inequalities in the positive-mark range. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def Conclusion (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Prop :=
  (∀ u ∈ H, spokes G H u = 8 →
    (∀ v ∈ H, ¬ G.Adj u v) ∧
    (∀ v ∈ H, ∃ l ∈ lows H, Bare G u l ∧ G.Adj v l)) ∧
  (∀ x ∈ H, bareDegree G x ≤ 11 ∧
    (10 ≤ bareDegree G x → bareDegree G x + spokes G H x ≤ 15))

def Goal : Prop :=
  ∀ {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)},
    ManyHigh.Context G H → H.card = 13 → G.indepNum = 12 →
    eightTenHighs G H = ∅ →
    1 ≤ (H.filter fun x => spokes G H x = 8).card →
    (H.filter fun x => spokes G H x = 8).card ≤ 5 → Conclusion G H

theorem grade_tradeoff {b c : ℕ} (hTop : b ≤ 11) (hCut : 10 ≤ b → b+c ≤ 15)
    (hMark : c=8 → b=8) :
    3*b + (if c=8 then 3 else 0) ≤ 27 + 2*(7-c) := by
  split <;> omega

theorem future_probe_bound (J : Finset (Fin 67)) (h : Conclusion G H)
    (h8 : ∀ u ∈ H, spokes G H u = 8 → bareDegree G u = 8)
    (hRaw : (∑ x ∈ J, bareDegree G x) ≤
      5*(J \ H).card + ∑ x ∈ J ∩ H, bareDegree G x) :
    3*(∑ x ∈ J, bareDegree G x) +
      3*((J ∩ H).filter (fun x => spokes G H x = 8)).card ≤
    15*J.card + 12*(J ∩ H).card + 2*(∑ x ∈ J ∩ H, (7-spokes G H x)) := by
  have hp (x : Fin 67) (hx : x ∈ J ∩ H) :
      3*bareDegree G x + (if spokes G H x=8 then 3 else 0) ≤
        27+2*(7-spokes G H x) := by
    have he := h.2 x (mem_inter.mp hx).2
    exact grade_tradeoff he.1 he.2 (h8 x (mem_inter.mp hx).2)
  have ht := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul,
      sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at ht
  have hsize := card_sdiff_add_card_inter J H
  omega

theorem conclusion_of_boundary_exclusions
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hMeet : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ∃ l ∈ lows H, Bare G u l ∧ G.Adj v l)
    (hTop : ∀ x ∈ H, bareDegree G x ≤ 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x))
    (hNoElevenFive : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 5)
    (hNoTenSix : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≠ 6) : Conclusion G H := by
  refine ⟨fun u hu h8 => ⟨hIso u hu h8,hMeet u hu h8⟩,fun x hx => ⟨hTop x hx,?_⟩⟩
  intro hTen
  have hg := hGrade x hx
  rcases (show bareDegree G x = 10 ∨ bareDegree G x = 11 by have := hTop x hx; omega) with h | h
  · have hc := hNoTenSix x hx h
    omega
  · have hc := hNoElevenFive x hx h
    omega

theorem marked_grade (h : Conclusion G H) (u : Fin 67) (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    bareDegree G u = 8 := by
  have hz : bareContacts G H u = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun v hv =>
      (h.1 u hu hu8).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1)
  obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
  rw [hEq,hz,hu8] at hCut
  omega

#print axioms grade_tradeoff
#print axioms future_probe_bound
#print axioms conclusion_of_boundary_exclusions
#print axioms marked_grade
end Erdos151.Order67.AfterIsolation
