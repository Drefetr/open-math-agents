import Order67ThirteenHighTwelveFourLeafObligations

/-! A finite shortening of a zero-mark grade ceiling, justified by the graph-level windows. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph

def shortBounds (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → ℕ)
    (i : Fin 13) (b : ℕ) (S : Finset (Fin 13)) (n : ℕ) : Bool :=
  let u := n-b
  let t := contacts F S i
  let q := b-u-t
  decide (i ∉ S ∧ b ≤ n ∧ S.card ≤ n ∧ contacts F univ i ≤ t+u ∧ S.card ≤ t+2*u ∧ q ≤ n-S.card ∧
    (n = 12 → 4 ≤ (S.filter (fun j => contacts F univ j = 1 ∧ 8 ≤ cap j)).card) ∧
    floorAt n + (∑ j ∈ S, (7 - (cap j - contacts F univ j))) + max q (2-t) +
      (∑ j ∈ (univ \ S).erase i, (2 - contacts F S j)) ≤ 5*n + 26)

def supports (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] : List (Finset (Fin 13)) :=
  (atlasListSubsets (List.finRange 13)).filter (atlasIndependentCheck F)

theorem mem_supports {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {S : Finset (Fin 13)}
    (h : AtlasIndependentMask F S) : S ∈ supports F :=
  List.mem_filter.mpr ⟨atlasFinset_mem_listSubsets S,(atlasIndependentCheck_true_iff F S).mpr h⟩

def rootCheck (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → ℕ) (i : Fin 13) (b : ℕ) : Bool :=
  (supports F).any (fun S => [9,10,11,12].any (shortBounds F cap i b S))

theorem rootCheck_of_window {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {cap : Fin 13 → ℕ}
    {i : Fin 13} {b : ℕ} (h : BareWindow F cap i b) : rootCheck F cap i b = true := by
  obtain ⟨S,n,hInd,hi,hn,hTop,hb,hw,hLeaf,hOld,hGrow,hLow,_,hMiss⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨S,mem_supports hInd,List.any_eq_true.mpr ⟨n,?_,?_⟩⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · exact decide_eq_true ⟨hi,hb,hw,hOld,hGrow,hLow,hLeaf,hMiss⟩

def maximumCheck (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → ℕ) : Bool :=
  (supports F).any (fun S => decide (S.card ≤ 12 ∧
    (∑ i ∈ S, (7 - (cap i - contacts F univ i))) +
    (∑ i ∈ univ \ S, (2 - contacts F S i)) ≤ 2 ∧ ∀ a : Fin 4, leafLabel a ∈ S))

theorem maximumCheck_of_window {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {cap : Fin 13 → ℕ}
    {S : Finset (Fin 13)} (h : MaxWindowOn F cap S) (hL : ∀ a, leafLabel a ∈ S) : maximumCheck F cap = true :=
  List.any_eq_true.mpr ⟨S,mem_supports h.1,decide_eq_true ⟨h.2.1,h.2.2,hL⟩⟩

def lowerAt (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (i : Fin 13) (cap : Fin 13 → ℕ) : Fin 13 → ℕ :=
  if 8 ≤ cap i ∧ rootCheck F cap i (cap i) = false then Function.update cap i (cap i-1) else cap

theorem lowerAt_sound {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {grade cap : Fin 13 → ℕ}
    (hCap : ∀ j, grade j ≤ cap j) (i : Fin 13)
    (hWin : 7 ≤ grade i → BareWindow F cap i (grade i)) :
    ∀ j, grade j ≤ lowerAt F i cap j := by
  unfold lowerAt
  split
  next h =>
    intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      have hh := hCap i
      by_contra! hBig
      have hEq : grade i = cap i := by omega
      have ht := rootCheck_of_window (hWin (by omega))
      rw [hEq,h.2] at ht
      contradiction
    · rw [Function.update_of_ne he]
      exact hCap j
  next => exact hCap

def replaySteps (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] :
    List (Fin 13) → (Fin 13 → ℕ) → (Fin 13 → ℕ)
  | [], cap => cap
  | i :: tail, cap => replaySteps F tail (lowerAt F i cap)

theorem replaySteps_sound {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {grade : Fin 13 → ℕ}
    (hWin : ∀ cap, (∀ i, grade i ≤ cap i) → ∀ i, 7 ≤ grade i → BareWindow F cap i (grade i))
    (steps : List (Fin 13)) (cap : Fin 13 → ℕ) (hCap : ∀ i, grade i ≤ cap i) :
    ∀ j, grade j ≤ replaySteps F steps cap j := by
  induction steps generalizing cap with
  | nil => exact hCap
  | cons i rest ih => exact ih _ (lowerAt_sound hCap i (hWin cap hCap i))

theorem infeasible_of_replay {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] (steps : List (Fin 13))
    (cap := replaySteps F steps (fun i => initialCap (contacts F univ i)))
    (hCap : cap = replaySteps F steps (fun i => initialCap (contacts F univ i)) := by rfl)
    (hReject : (∀ i, cap i < 10) ∨ maximumCheck F cap = false ∨
      ∃ i, cap i < max 6 (contacts F univ i)) : ¬ Feasible F := by
  rintro ⟨g,hBounds,⟨i,hi⟩,_,hWin⟩
  have hTop := replaySteps_sound (fun c hc => (hWin c hc).2) steps _ (fun j => (hBounds j).2.2)
  rw [← hCap] at hTop
  rcases hReject with h | h | ⟨j,h⟩
  · have := h i
    have := hTop i
    omega
  · obtain ⟨S,hS,hL⟩ := (hWin cap hTop).1
    have ht := maximumCheck_of_window hS hL
    rw [h] at ht
    contradiction
  · have := hTop j
    have := hBounds j
    omega

#print axioms rootCheck_of_window
#print axioms maximumCheck_of_window
#print axioms replaySteps_sound
#print axioms infeasible_of_replay
end Erdos151.Order67.RankTwelveSupport
