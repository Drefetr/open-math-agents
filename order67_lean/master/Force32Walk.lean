import order67_lean.master.ForceChoice
import order67_lean.master.Force32Grid
import order67_lean.master.WeightedBudget
import order67_lean.master.NineForce

/-! Charge the actual live deletions against the checked weighted table.
A neighbour forced out together with the chosen vertex raises the minimum
excess drop from eight to fourteen, to eighteen for two forced
neighbours, and to twenty-two for three or more. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

namespace Force32Walk

private theorem grid_step {e d : Int} (lo : 18 ≤ e) (hi : e ≤ 88)
    (even : e % 2 = 0) (a : 0 ≤ d) (b : d ≤ 190) :
    loss32 e (d-1) ≤ loss32 e d ∧ loss32 (e-2) d ≤ loss32 e d := by
  have h := (Bool.and_eq_true _ _ |>.mp (grid32_checked lo hi even)).1
  have z := of_decide_eq_true (List.all_eq_true.mp h d.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg a] at z

private theorem grid_debt {e d u : Int} (lo : 18 ≤ e) (hi : e ≤ 88)
    (even : e % 2 = 0) (a : 0 ≤ d) (b : d ≤ u) (c : u ≤ 190) :
    loss32 e d ≤ loss32 e u := by
  by_cases eq : d = u
  · subst u; exact Int.le_refl _
  exact Int.le_trans (grid_debt lo hi even a (by omega : d ≤ u-1) (by omega))
    (grid_step lo hi even (by omega) c).1
termination_by (u-d).toNat
decreasing_by omega

private theorem grid_energy {e d u : Int} (lo : 18 ≤ e) (hi : u ≤ 88)
    (ev : e % 2 = 0) (ev' : u % 2 = 0) (a : 0 ≤ d) (b : d ≤ 190) (c : e ≤ u) :
    loss32 e d ≤ loss32 u d := by
  by_cases eq : e = u
  · subst u; exact Int.le_refl _
  exact Int.le_trans (grid_energy lo (by omega : u-2 ≤ 88) ev (by omega) a b (by omega))
    (grid_step (by omega) hi ev' a b).2
termination_by (u-e).toNat
decreasing_by omega

private theorem even_energy (G : Host) (P : Set67) : energy G P % 2 = 0 := by
  unfold energy
  rw [LowerDensity.even_exc]
  omega

private theorem debt_cap (G : Host) (P : Set67) (top : count (live G P) ≤ 35) :
    liveDebt G P ≤ 190 := by
  have h : liveDebt G P ≤ (count (live G P) : Int) * 5 := by
    rw [liveDebt,← total_keep]
    apply Exterior41.total_le
    intro v
    unfold keep
    split <;> omega
  omega

private theorem state (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (bad : ¬ Colourable (inherited G P)) :
    27 ≤ count (live G P) ∧ 18 ≤ energy G P := by
  obtain ⟨Q,h,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  exact ⟨Nat.le_trans (fl Q h) (count_mono (WitnessCore.supported_live h s)),
    Int.le_trans (ex Q h) (energy_contains k h s)⟩

private theorem grid_mono {e d E D : Int} (lo : 18 ≤ e) (hi : E ≤ 88)
    (ev : e % 2 = 0) (ev' : E % 2 = 0) (a : 0 ≤ d) (b : D ≤ 190)
    (c : e ≤ E) (f : d ≤ D) : loss32 e d ≤ loss32 E D :=
  Int.le_trans (grid_energy lo hi ev ev' a (by omega) c)
    (grid_debt (by omega) hi ev' a f b)

private theorem below_mono {p : Move} {e d q l r u : Int} (hh : 0 ≤ p.2.2)
    (h : below p e d q l r) (le : r ≤ u) : below p e d q l u := by
  have := Int.mul_le_mul_of_nonneg_left
    (show designated q - u ≤ designated q - r by omega) hh
  unfold below actionCost at *
  omega

private theorem costs {p : Move} {e d L q l r : Int}
    (ok : checkMove32 loss32 p e d L = true)
    (q0 : 0 ≤ q) (l0 : 0 ≤ l) (ql : l + q ≤ 5) (r8 : r ≤ 8 + q)
    (b : below p e d q l r) :
    546 + (44*q + 102*l) ≤ L ∧
    (r ≤ 7 → 18 ≤ e - (if r = 0 then 8 else if r = 1 then 14 else if r = 2 then 18 else 22) - 2*q →
      585 + (44*q + 102*l) + loss32 (e - (if r = 0 then 8 else if r = 1 then 14 else if r = 2 then 18 else 22) - 2*q)
        (min 190 (d+5-2*(q+l))) ≤ L) := by
  simp only [checkMove32,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have ch := ok.2 q.toNat (List.mem_range.mpr (by omega)) l.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg q0,Int.toNat_of_nonneg l0] at ch
  refine ⟨ch.1.1.1.1 (below_mono ok.1.2 b r8),?_⟩
  intro r7
  by_cases h : r = 0
  · rw [if_pos h]
    exact ch.1.1.1.2 (h ▸ b)
  rw [if_neg h]
  by_cases one : r = 1
  · rw [if_pos one]
    exact ch.1.1.2 (one ▸ b)
  rw [if_neg one]
  by_cases two : r = 2
  · rw [if_pos two]
    exact ch.1.2 (two ▸ b)
  rw [if_neg two]
  exact ch.2 (below_mono ok.1.2 b r7)

private theorem force_drop (k : K4Free G) {x : V} (hx : live G P x)
    (top : count (live G P) ≤ 35) (more : 27 ≤ count (live G (erase P x))) :
    forced G P x ≤ 7 ∧ energy G (erase P x) ≤
      energy G P - (if forced G P x = 0 then 8 else if forced G P x = 1 then 14 else
        if forced G P x = 2 then 18 else 22) - 2 * extra G P x := by
  have eq := discarded_size G P x
  have h := energy_drop_turan k hx eq
  have r := force_size hx
  have rz := (force_limits G P x).1
  have scan : (List.range 8).all (fun n =>
      let c : Int := n + 1
      decide (8 ≤ 8*c - 2*(c*c/3) ∧ (2 ≤ c → 14 ≤ 8*c - 2*(c*c/3)) ∧
        (3 ≤ c → 18 ≤ 8*c - 2*(c*c/3)) ∧ (4 ≤ c → 22 ≤ 8*c - 2*(c*c/3)))) = true := by
    decide +kernel
  have chk := of_decide_eq_true (List.all_eq_true.mp scan (count (discarded G P x)-1)
    (List.mem_range.mpr (by omega)))
  rw [show ((count (discarded G P x)-1 : Nat) : Int) + 1 = count (discarded G P x) by omega] at chk
  repeat' split
  all_goals omega

private theorem terminal {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 9) :
    29 * 1336 - (ComparisonFloors.val weightedBounds j : Int) - 974*(j : Int) ≤
      546 + 585*((j : Int) - 1) := by
  have scan : (List.range 9).all (fun i =>
      decide (29 * 1336 - (ComparisonFloors.val weightedBounds (i+1) : Int) -
        974*((i : Int)+1) ≤ 546 + 585*(i : Int))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp scan (j-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel lo] at h
  omega

/-- Follow only actual live graphs. The table action uses the upper
debt endpoint, but pays no more than the entry at the lower endpoint. -/
theorem suffix {P : Set67} (k : K4Free G) (cap : Cap G)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) (top : count (live G P) ≤ 35)
    (high : energy G P ≤ 88) :
    ∃ (j : Nat) (S : Set67), Colourable (inherited G S) ∧ count S + j = count P ∧
      1 ≤ j ∧ 18 + 8*((j : Int)-1) ≤ energy G P ∧
      potential G S + 974*(j : Int) + (546 + 585*((j : Int)-1)) -
        loss32 (energy G P) (liveDebt G P) ≤ potential G P := by
  obtain ⟨sz,lo⟩ := state k fl ex bad
  have even := even_energy G P
  have up := debt_cap G P top
  have test := grid32_checked lo high even
  rw [test32,Bool.and_eq_true] at test
  obtain ⟨a,d,p,ea,ad,hd,ok⟩ := bands32_sound test.2 (debt_energy k cap P) up
  have bill := grid_debt lo high even (by omega) ad up
  have prices : 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  obtain ⟨x,hx,b⟩ := force_choice k (fun A _ => nine_force A k) sz (by omega) prices hd
  obtain ⟨q,l,ql⟩ := slack_bounds k cap hx
  obtain ⟨last,cont⟩ := costs ok q l ql (force_limits G P x).2 b
  have pay := weighted_step k cap hx
  have card := size_step (WitnessCore.live_subset hx)
  by_cases good : Colourable (inherited G (erase P x))
  · exact ⟨1,_,good,card,by decide,by omega,by omega⟩
  obtain ⟨sz2,lo2⟩ := state k fl ex good
  obtain ⟨r7,drop⟩ := force_drop k hx top sz2
  have charge := cont r7 (lo2.trans drop)
  have dec := shrink hx
  have top2 : count (live G (erase P x)) ≤ 35 := by omega
  have d2 := debt_energy k cap (erase P x)
  have up2 := debt_cap G _ top2
  have nxt : liveDebt G (erase P x) ≤ min 190 (d+5-2*(extra G P x+slackAt G P x)) := by
    have := debt_step k cap hx
    unfold slackAt
    omega
  have mono := grid_mono lo2 (by omega) (even_energy G (erase P x))
    (by repeat' split
        all_goals omega) (by omega) (by omega) drop nxt
  obtain ⟨j,S,c,hc,hj,base,out⟩ := suffix k cap fl ex good top2 (by omega)
  exact ⟨j+1,S,c,by omega,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hx

end Force32Walk

/-- The weighted payment at the original host for support at most 35. -/
theorem force32_payment (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (top : supportSize G ≤ 35)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (hi : exc (J G) ≤ 88) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {r : V → Nat} (ret : ∀ x, Retains G x (r x)) :
    87 * 1336 ≤ wScore G r (loss32 (exc (J G)) (debt G)) := by
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  have sz : count (live G (fun _ => True)) ≤ 35 := by
    rw [WitnessCore.live_all]
    exact top
  have upper : energy G (fun _ => True) ≤ 88 := by
    rw [energy,WitnessCore.live_all]
    exact hi
  obtain ⟨j,S,c,card,pos,base,paid⟩ := Force32Walk.suffix k cap fl ex start sz upper
  rw [count_all] at card
  have bound := Force32Walk.terminal pos (by omega)
  have term := weighted_terminal k cap nine ten card (by omega) c
  have zero := saving_zero stop ret
  unfold Trim.saving at zero
  have fullEq : residual G (fun _ => True) = 2 * twice (Trim.bare G) + twice (marked G) := by
    rw [residual,mass_univ,mass_univ]
  unfold potential at paid
  have rootE : energy G (fun _ => True) = exc (J G) := by
    rw [energy,WitnessCore.live_all]
    rfl
  rw [rootE,debt_root,fees_root,fullEq] at paid
  unfold wScore
  omega

end Erdos151.Order67.Master
