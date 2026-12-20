import order67_lean.master.Ratio
import order67_lean.master.DropBound
import order67_lean.master.Grid29

/-! Prove the ordinary deletion inequality on the inherited marked graph.
The certificate can request either a minimum payment cost or an average
over the vertices with positive shifted excess. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67}

private theorem grid_step {e d : Int} (lo : 18 ≤ e) (hi : e ≤ 88)
    (even : e % 2 = 0) (a : 0 ≤ d) (b : d ≤ 190) :
    loss29 e (d-1) ≤ loss29 e d ∧ loss29 (e-2) d ≤ loss29 e d := by
  have h := (Bool.and_eq_true _ _ |>.mp (grid_checked lo hi even)).1
  have z := of_decide_eq_true (List.all_eq_true.mp h d.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg a] at z

private theorem grid_debt {e d u : Int} (lo : 18 ≤ e) (hi : e ≤ 88)
    (even : e % 2 = 0) (a : 0 ≤ d) (b : d ≤ u) (c : u ≤ 190) :
    loss29 e d ≤ loss29 e u := by
  by_cases eq : d = u
  · subst u; exact Int.le_refl _
  exact Int.le_trans (grid_debt lo hi even a (by omega : d ≤ u-1) (by omega))
    (grid_step lo hi even (by omega) c).1
termination_by (u-d).toNat
decreasing_by omega

private theorem grid_energy {e d u : Int} (lo : 18 ≤ e) (hi : u ≤ 88)
    (ev : e % 2 = 0) (ev' : u % 2 = 0) (a : 0 ≤ d) (b : d ≤ 190) (c : e ≤ u) :
    loss29 e d ≤ loss29 u d := by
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

private theorem debt_cap (G : Host) (P : Set67) (top : count (live G P) ≤ 38) :
    liveDebt G P ≤ 190 := by
  have h : liveDebt G P ≤ (count (live G P) : Int) * 5 := by
    rw [liveDebt,← total_keep]
    apply Exterior41.total_le
    intro v
    unfold keep
    split <;> omega
  omega

private theorem pick29 (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (inherited G P)) (sz : 27 ≤ count (live G P))
    {r t d : Int} (tHi : (count (live G P) : Int) ≤ t) (dHi : liveDebt G P ≤ d)
    (pos : 0 < energy G P - t*r) :
    ∃ x, live G P x ∧ candidates29 r t (energy G P) d (extra G P x) (slackAt G P x) := by
  unfold candidates29
  by_cases neg : r < 0
  · obtain ⟨x,hx,b⟩ := ordinary_choice k cap bad sz
    exact ⟨x,hx,by rw [if_pos neg]; omega⟩
  have tr := Int.mul_le_mul_of_nonneg_right tHi (Int.not_lt.mp neg)
  obtain ⟨x,hx,q,a⟩ := ratio_choice k cap bad r (by omega)
  have := Int.mul_le_mul_of_nonneg_right dHi (Int.sub_nonneg_of_le (Int.le_of_lt q))
  have left := Int.mul_le_mul_of_nonneg_right
    (show energy G P - t*r ≤ energy G P - (count (live G P) : Int)*r by omega)
    (slack_bounds k cap hx).2.1
  refine ⟨x,hx,?_⟩
  rw [if_neg neg]
  refine ⟨q,Int.le_trans (Int.le_trans left a) ?_⟩
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

private theorem turan29 (k : K4Free G) {x : V} (hx : live G P x)
    (top : count (live G P) ≤ 38) (more : 27 ≤ count (live G (erase P x))) :
    energy G (erase P x) ≤ energy G P - 8 - 2 * extra G P x := by
  have eq := discarded_size G P x
  have h := energy_drop_turan k hx eq
  have := shrink hx
  have scan : (List.range 11).all (fun n =>
      let c : Int := n + 1
      decide (8 ≤ 8*c - 2*(c*c/3))) = true := by decide +kernel
  have chk := of_decide_eq_true (List.all_eq_true.mp scan (count (discarded G P x)-1)
    (List.mem_range.mpr (by omega)))
  rw [show ((count (discarded G P x)-1 : Nat) : Int) + 1 = count (discarded G P x) by omega] at chk
  omega

def Route29 (e d t L : Int) : Prop :=
  ∃ r T D z, t ≤ T ∧ d ≤ D ∧ z ≤ L ∧ step29 loss29 r T e D z = true

theorem grid_route {e d t : Int} (lo : 18 ≤ e) (hi : e ≤ 88) (even : e % 2 = 0)
    (low : e ≤ d) (up : d ≤ 190) (sm : t ≤ 38) : Route29 e d t (loss29 e d) := by
  have test := grid_checked lo hi even
  rw [test29,Bool.and_eq_true] at test
  obtain ⟨a,b,r,l,p,q,v⟩ := bands29_sound test.2 low up
  exact ⟨r,38,b,loss29 e a,sm,q,grid_debt lo hi even (by omega) p up,v⟩

private theorem state29 (k : K4Free G) (fl : WitnessCore.OrderFloor G 27)
    (ex : ∀ Q, Witness G Q → 18 ≤ exc Q) (bad : ¬ Colourable (inherited G P)) :
    27 ≤ count (live G P) ∧ 18 ≤ energy G P := by
  obtain ⟨Q,h,s⟩ := WitnessCore.noncolourable_inherited_iff.mp bad
  exact ⟨Nat.le_trans (fl Q h) (count_mono (WitnessCore.supported_live h s)),
    Int.le_trans (ex Q h) (energy_contains k h s)⟩

private theorem step29_sound {r t e d L q l : Int} (ok : step29 loss29 r t e d L = true)
    (q0 : 0 ≤ q) (l0 : 0 ≤ l) (ql : l + q ≤ 5) (p : candidates29 r t e d q l) :
    4 + 2*q + 4*l ≤ L ∧ (e-8-2*q < 18 ∨
      20 + loss29 (e-8-2*q) (min 190 (d+5-2*(q+l))) + 2*q + 4*l ≤ L) := by
  simp only [step29,Bool.and_eq_true,List.all_eq_true] at ok
  have c := ok.2 q.toNat (List.mem_range.mpr (by omega)) l.toNat (List.mem_range.mpr (by omega))
  simpa only [Int.toNat_of_nonneg q0,Int.toNat_of_nonneg l0,if_pos p,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using c

/-- Each further deletion consumes at least eight excess units. The term
56 is 36 units of payment plus a 20-unit change in the comparison loss. -/
theorem ordinary_suffix {P : Set67} (k : K4Free G) (cap : Cap G)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (bad : ¬ Colourable (inherited G P)) (top : count (live G P) ≤ 38)
    (high : energy G P ≤ 88) {L : Int}
    (route : Route29 (energy G P) (liveDebt G P) (count (live G P)) L) :
    ∃ (j : Nat) (S : Set67), Colourable (inherited G S) ∧ count S + j = count P ∧
      1 ≤ j ∧ 18 + 8*((j : Int)-1) ≤ energy G P ∧
      residual G S + 56*(j : Int) - 16 - L ≤ residual G P := by
  obtain ⟨r,t,d,z,ht,hd,hz,ok⟩ := route
  obtain ⟨sz,lo⟩ := state29 k fl ex bad
  have pos : 0 < energy G P - t*r := by
    simp only [step29,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1
  obtain ⟨x,hx,p⟩ := pick29 k cap bad sz ht hd pos
  obtain ⟨q,l,ql⟩ := slack_bounds k cap hx
  obtain ⟨last,cont⟩ := step29_sound ok q l ql p
  have pay : residual G (erase P x) + 36 - 2 * extra G P x - 4 * slackAt G P x ≤
      residual G P := by
    have step := pay_step k hx
    unfold payAt at step
    unfold slackAt extra
    omega
  have sz' := size_step (WitnessCore.live_subset hx)
  by_cases good : Colourable (inherited G (erase P x))
  · exact ⟨1,_,good,sz',by decide,by omega,by omega⟩
  obtain ⟨sz2,lo2⟩ := state29 k fl ex good
  have dec := shrink hx
  have top2 : count (live G (erase P x)) ≤ 38 := by omega
  have drop := turan29 k hx top sz2
  have e2 := even_energy G (erase P x)
  have d2 := debt_energy k cap (erase P x)
  have up := debt_cap G _ top2
  have h2 : energy G (erase P x) ≤ 88 := by omega
  have charge := grid_route lo2 h2 e2 d2 up
    (by omega : (count (live G (erase P x)) : Int) ≤ 38)
  obtain ⟨j,S,c,a,b,f,out⟩ := ordinary_suffix k cap fl ex good top2 h2 charge
  have nxt : liveDebt G (erase P x) ≤ min 190 (d+5-2*(extra G P x+slackAt G P x)) := by
    have := debt_step k cap hx
    unfold slackAt
    omega
  have even := even_energy G P
  have mono := grid_energy lo2 (by omega) e2 (by omega) (by omega) up drop
  have debt := grid_debt (show 18 ≤ energy G P - 8 - 2*extra G P x by omega)
    (by omega) (by omega) (by omega) nxt (by omega)
  exact ⟨j+1,S,c,by omega,by omega,by omega,by omega⟩
termination_by count (live G P)
decreasing_by exact shrink hx

end Erdos151.Order67.Master
