import order67_lean.master.Upper35

/-! At excess 42 the active order can limit the number of live
deletions more sharply than the excess. Average the actual weighted
price before taking its integer part. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

private theorem short_choice (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (inherited G P)) (_sz : 28 ≤ count (live G P)) :
    ∃ x, live G P x ∧ (count (live G P) : Int) * (102 * slackAt G P x + 44 * extra G P x) ≤
      102 * liveDebt G P - 58 * energy G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  obtain ⟨v,hv⟩ := WitnessCore.support_nonempty w.2
  let cost := fun y => 102 * slackAt G P y + 44 * extra G P y
  have nonneg {y} (h : live G P y) : 0 ≤ cost y := by
    obtain ⟨_,_,_⟩ := slack_bounds k cap h
    unfold cost
    omega
  obtain ⟨x,hx,least⟩ := minimise (fun y => (cost y).toNat) (live G P)
    v (WitnessCore.supported_live w s v hv)
  refine ⟨x,hx,?_⟩
  change (count (live G P) : Int) * cost x ≤ _
  rw [← total_keep,liveDebt,energy_live k,← total_mul,← total_mul,← total_sub]
  apply Exterior41.total_le
  intro y
  by_cases hy : live G P y
  · simp only [keep,if_pos hy]
    have cmp : cost x ≤ cost y := by
      have := least y hy
      have := nonneg hy
      omega
    refine Int.le_trans cmp ?_
    unfold cost slackAt extra
    omega
  simp [keep,hy]

private theorem live_floor (fl : WitnessCore.OrderFloor G 28)
    (bad : ¬ Colourable (inherited G P)) : 28 ≤ count (live G P) := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  exact Nat.le_trans (fl Q w) (count_mono (WitnessCore.supported_live w s))

private theorem last28 (f : Facts G) (l : Lower) (fl : WitnessCore.OrderFloor G 28)
    (size : count (live G P) = 28) (debtBound : liveDebt G P ≤ 56)
    (card : count P + 1 = 67) (bad : ¬ Colourable (inherited G P)) :
    35665 + 974 - 146 ≤ potential G P := by
  obtain ⟨Q,w,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  have lo := Int.le_trans (f.individual Q w) (energy_contains f.free w s)
  obtain ⟨x,hx,b⟩ := short_choice f.free f.cap bad (by omega)
  rw [size] at b
  obtain ⟨q,r,_⟩ := slack_bounds f.free f.cap hx
  have pay := weighted_step f.free f.cap hx
  have good : Colourable (inherited G (erase P x)) := by
    apply Classical.byContradiction
    intro h
    have := live_floor fl h
    have := shrink hx
    omega
  have := size_step (WitnessCore.live_subset hx)
  have z : 35665 ≤ potential G (erase P x) :=
    weighted_terminal f.free f.cap l.nine l.ten (j := 2) (by omega) (by decide) good
  have step : slackAt G P x = 0 ∨ slackAt G P x = 1 := by omega
  rcases step with h|h <;> omega

def shortCost (t : Nat) (d : Int) : Int :=
  if t = 28 then 648 else if t = 29 ∧ d ≤ 51 then 1365 else loss32 42 d

theorem short_payment35 (f : Facts G) (l : Lower) (stop : NoSigning G)
    (fl : WitnessCore.OrderFloor G 28) (top : supportSize G ≤ 32)
    (eq : exc (J G) = 42) (db : debt G ≤ 57) {r : V → Nat} (ret : ∀ x, Retains G x (r x)) :
    87 * 1336 ≤ wScore G r (shortCost (supportSize G) (debt G)) := by
  by_cases useShort : supportSize G = 28 ∨ supportSize G = 29 ∧ debt G ≤ 51
  case neg =>
    have h := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
      (by omega) l.nine l.ten ret
    rw [eq] at h
    simpa only [shortCost,if_neg (not_or.mp useShort).1,if_neg (not_or.mp useShort).2] using h
  let A : Set67 := fun _ => True
  have start : ¬ Colourable (inherited G A) :=
    fun h => f.bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  have size : count (live G A) = supportSize G := by rw [WitnessCore.live_all]; rfl
  have sz := live_floor fl start
  obtain ⟨x,hx,b⟩ := short_choice f.free f.cap start sz
  obtain ⟨q,r',_⟩ := slack_bounds f.free f.cap hx
  have e : energy G A = 42 := by rw [energy,WitnessCore.live_all]; exact eq
  rw [e,size,debt_root] at b
  have pay := weighted_step f.free f.cap hx
  have one : count (erase A x) + 1 = 67 :=
    (size_step (WitnessCore.live_subset hx)).trans (count_all 67)
  have low : 29 * 1336 - shortCost (supportSize G) (debt G) ≤ potential G A := by
    by_cases good : Colourable (inherited G (erase A x))
    · have z : 37224 ≤ potential G (erase A x) :=
        weighted_terminal f.free f.cap l.nine l.ten one (by decide) good
      rcases useShort with h|⟨h,d⟩ <;> rw [h] at b ⊢
      · rw [shortCost,if_pos rfl]
        have step : slackAt G A x = 0 ∨ slackAt G A x = 1 := by omega
        rcases step with u|u <;> omega
      rw [shortCost,if_neg (by decide),if_pos ⟨rfl,d⟩]
      omega
    have nextSize := live_floor fl good
    have := shrink hx
    have n : supportSize G = 29 := by omega
    have d : debt G ≤ 51 := by omega
    have next := debt_step f.free f.cap hx
    rw [debt_root] at next
    have bound : liveDebt G (erase A x) ≤ 56 := by
      unfold slackAt at r'
      omega
    have z := last28 f l fl (by omega) bound one good
    rw [n] at b ⊢
    rw [shortCost,if_neg (by decide),if_pos ⟨rfl,d⟩]
    by_cases u : slackAt G A x = 0 <;> omega
  have zero := saving_zero stop ret
  unfold Trim.saving at zero
  unfold potential A residual at low
  rw [fees_root,mass_univ,mass_univ] at low
  unfold wScore
  omega

end Erdos151.Order67.Master
