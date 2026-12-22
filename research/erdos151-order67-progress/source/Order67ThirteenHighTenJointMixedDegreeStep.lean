import Order67ThirteenHighTenJointMixedCheck

/-! A rejected interval of start lengths gives a sound degree-cap update. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open IndependentIntervalAudit (rejectGradeInterval)
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (lows)
open scoped Classical

theorem degree_refinement_of_checked_mixed_interval {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {a k : ℕ} (ha : bareDegree G (e i) = a) (ha6 : 6 ≤ a) (hk : k ≤ 4)
    (hCheck : rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j) (a + k) 10 = true) :
    let cap := min 13 (a + nonbareRamseyCap k) - (if k = 0 then 1 else 0)
    G.degree (e i) - purity G (e i) ≤ cap ∧
      ordinaryContacts G (lows H) (e i) - purity G (e i) ≤ cap - bareContacts G H (e i) := by
  have hK := link_cap_of_rejected_mixed_window_checks ctx hH hAlpha hHigh hImage hAdj i
    lo hi d l hGrades hDegree hLow ha ha6 hCheck
  have hD : G.degree (e i) ≤ 13 := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) (e i)
  have h := degree_refinement (H := H) ctx.fourFree hD hk hk hK
    (fun T hT hTi => hK T (hT.trans inter_subset_left) hTi)
  dsimp only at h ⊢
  rw [ha] at h
  exact ⟨h.1,h.2.trans (Nat.sub_le_sub_right (min_le_left _ _) _)⟩

#print axioms degree_refinement_of_checked_mixed_interval

theorem degree_refinement_of_checked_mixed_intervals {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ v w, F.Adj v w ↔ Bare G (e v) (e w)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d l : Fin 67 → ℕ → ℕ)
    (hGrades : ∀ y ∈ H, lo y ≤ bareDegree G y ∧ bareDegree G y ≤ hi y)
    (hDegree : ∀ y ∈ H, G.degree y - purity G y ≤ d y (bareDegree G y))
    (hLow : ∀ y ∈ H, ordinaryContacts G (lows H) y - purity G y ≤ l y (bareDegree G y))
    {a ka kl : ℕ} (ha : bareDegree G (e i) = a) (ha6 : 6 ≤ a) (hka : ka ≤ 4) (hkl : kl ≤ 4)
    (hAllCheck : rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j)
      (a + ka) 10 = true)
    (hLowCheck : rejectGradeInterval (fun j => anyMixedWindow F (lo ∘ e) (hi ∘ e) (d ∘ e) (l ∘ e) i a j true)
      (a + kl) 10 = true) :
    let cap := min 13 (a + nonbareRamseyCap ka) - (if ka = 0 then 1 else 0)
    G.degree (e i) - purity G (e i) ≤ cap ∧
      ordinaryContacts G (lows H) (e i) - purity G (e i) ≤ min cap (a + nonbareRamseyCap kl) - bareContacts G H (e i) := by
  have hA := link_cap_of_rejected_mixed_window_checks ctx hH hAlpha hHigh hImage hAdj i
    lo hi d l hGrades hDegree hLow ha ha6 hAllCheck
  have hL := low_link_cap_of_rejected_mixed_window_checks ctx hH hAlpha hHigh hImage hAdj i
    lo hi d l hGrades hDegree hLow ha ha6 hLowCheck
  have hD : G.degree (e i) ≤ 13 := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) (e i)
  have h := degree_refinement (H := H) ctx.fourFree hD hka hkl hA hL
  dsimp only at h ⊢
  rwa [ha] at h

#print axioms degree_refinement_of_checked_mixed_intervals
end Erdos151.Order67.RankTenJoint
