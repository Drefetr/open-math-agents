import Order67ThirteenHighTenJointLabeledMixedWindow
import Order67ThirteenHighTenJointGradeInterval
import Order67TriangleFreeAtlasFiniteCheck

/-! Kernel-evaluable rejection of a necessary weighted mixed window. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph

instance (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (lo hi : Fin 13 → ℕ)
    (d l : Fin 13 → ℕ → ℕ) (i : Fin 13) (a j n u f : ℕ) (S : Finset (Fin 13)) (lowOnly : Bool) :
    Decidable (MixedWindowBoundsOn F lo hi d l i a j n u f S lowOnly) := by
  unfold MixedWindowBoundsOn
  infer_instance

def mixedWindowAtCheck (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (i : Fin 13) (a j n f : ℕ) (S : Finset (Fin 13))
    (lowOnly : Bool := false) : Bool :=
  decide (i ∉ S ∧ MixedWindowBoundsOn F lo hi d l i a j n (n - j) f S lowOnly) && atlasIndependentCheck F S

def anyMixedWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (i : Fin 13) (a j : ℕ) (lowOnly : Bool := false) : Bool :=
  (atlasListSubsets (List.finRange 13)).any (fun S =>
    mixedWindowAtCheck F lo hi d l i a j 9 7 S lowOnly || mixedWindowAtCheck F lo hi d l i a j 10 13 S lowOnly)

theorem anyMixedWindow_complete (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (i : Fin 13) (a j : ℕ)
    (lowOnly : Bool := false)
    (h : MixedWindowOn F lo hi d l i a j lowOnly) : anyMixedWindow F lo hi d l i a j lowOnly = true := by
  obtain ⟨S,n,u,f,hS,hiO,hCase,hBounds⟩ := h
  have hn := hBounds.1
  have hu : n - j = u := by omega
  have hAt : i ∉ S ∧ MixedWindowBoundsOn F lo hi d l i a j n (n - j) f S lowOnly := hu.symm ▸ ⟨hiO,hBounds⟩
  have hCheck : mixedWindowAtCheck F lo hi d l i a j n f S lowOnly = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hAt,(atlasIndependentCheck_true_iff F S).mpr hS⟩
  apply List.any_eq_true.mpr
  refine ⟨S,atlasFinset_mem_listSubsets S,?_⟩
  rcases hCase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hCheck]

theorem no_mixed_window_of_check_false (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj]
    (lo hi : Fin 13 → ℕ) (d l : Fin 13 → ℕ → ℕ) (i : Fin 13) (a j : ℕ)
    (lowOnly : Bool := false)
    (h : anyMixedWindow F lo hi d l i a j lowOnly = false) : ¬ MixedWindowOn F lo hi d l i a j lowOnly := by
  intro hW
  exact Bool.false_ne_true (h.symm.trans (anyMixedWindow_complete F lo hi d l i a j lowOnly hW))

#print axioms anyMixedWindow_complete
#print axioms no_mixed_window_of_check_false

open IndependentIntervalAudit (rejectGradeInterval rejected_grade_of_interval)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open ElevenHighThirteen (lows)
open scoped Classical

theorem link_cap_of_rejected_mixed_window_checks {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {a k : ℕ} (ha : bareDegree G (e i) = a) (ha6 : 6 ≤ a)
    (hCheck : rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j) (a + k) 10 = true) :
    ∀ K ⊆ nonbareOrdinary G (e i), G.IsIndepSet K → K.card ≤ k := by
  apply nonbare_independence_cap_of_rejected_mixed_windows ctx hH hAlpha hHigh hImage hAdj i
    lo hi d l hGrades hDegree hLow ha ha6
  intro j hj hj10
  exact no_mixed_window_of_check_false F _ _ _ _ i a j false (rejected_grade_of_interval _ _ _ _ hCheck hj hj10)

#print axioms link_cap_of_rejected_mixed_window_checks

theorem low_link_cap_of_rejected_mixed_window_checks {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {a k : ℕ} (ha : bareDegree G (e i) = a) (ha6 : 6 ≤ a)
    (hCheck : rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j true)
      (a + k) 10 = true) :
    ∀ K ⊆ nonbareOrdinary G (e i) ∩ lows H, G.IsIndepSet K → K.card ≤ k := by
  apply nonbare_low_independence_cap_of_rejected_mixed_windows ctx hH hAlpha hHigh hImage hAdj i
    lo hi d l hGrades hDegree hLow ha ha6
  intro j hj hj10
  exact no_mixed_window_of_check_false F _ _ _ _ i a j true (rejected_grade_of_interval _ _ _ _ hCheck hj hj10)

#print axioms low_link_cap_of_rejected_mixed_window_checks
end Erdos151.Order67.RankTenJoint
