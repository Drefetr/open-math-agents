import Mathlib.Tactic.SplitIfs
import Order67G11DynamicBoxes

/-! A cover of parameter boxes implies a lower bound for every feasible
initial position of the deletion game. -/
namespace Erdos151.Order67.G11Core.Dynamic

def Conclusions (W T E u d : Nat) : Prop :=
  18266 ≤ 14*W+12*T+7*d ∨
  11803 ≤ 9*W+7*T+2*E+4*u+7*d ∨
  15900 ≤ 12*W+9*T+8*E+11*u+9*d ∨
  12458 ≤ 9*W+9*T+9*E+23*u+7*d

def Inside (b : Box) (t E u d : Nat) : Prop :=
  b.t ≤ t ∧ t ≤ b.T ∧ b.e ≤ E ∧ E ≤ b.E ∧
  b.u ≤ u ∧ u ≤ b.U ∧ b.d ≤ d ∧ d ≤ b.D

structure Initial (t E u d : Nat) : Prop where
  ue : u ≤ E
  eu : E ≤ 5*u
  ed : E ≤ d
  dt : d ≤ 5*t
  ut : u ≤ t
  energy : t+E ≤ 74

def Quoted (W t E u d : Nat) : Prop :=
  ∀ U l D s S h, u ≤ U → l ≤ E → d ≤ D → s ≤ t → t ≤ S → E ≤ h →
    solve U l D 7 0 s S h ≤ W

variable {W t E u d : Nat} {b : Box}

private theorem split_inside (inB : Inside b t E u d) :
    Inside (splitBox b).1 t E u d ∨ Inside (splitBox b).2 t E u d := by
  unfold Inside at *
  unfold splitBox
  dsimp only
  split_ifs <;> dsimp only <;> omega

private theorem narrow_inside (init : Initial t E u d) (inB : Inside b t E u d) :
    Inside (narrow b) t E u d := by
  obtain ⟨ue,eu,ed,dt,ut,en⟩ := init
  obtain ⟨at',bt,ae,be,au,bu,ad,bd⟩ := inB
  have lo : max b.e b.u ≤ E := by omega
  have hi : E ≤ min (min b.E (5*b.U)) (min (74-b.t) b.D) := by omega
  have lv : max b.u ((max b.e b.u+4)/5) ≤ u := by omega
  have ht : t ≤ min b.T (74-max b.e b.u) := by omega
  unfold Inside narrow
  dsimp only
  exact ⟨by omega,ht,lo,hi,lv,by omega,by omega,by omega⟩

private theorem test_grow {w s e v x : Nat} (ok : test w (s+e) e v x = true)
    (hw : w ≤ W) (hs : s ≤ t) (he : e ≤ E) (hv : v ≤ u) (hx : x ≤ d) :
    Conclusions W (t+E) E u d := by
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at ok
  unfold Conclusions
  omega

private theorem passes_sound (init : Initial t E u d) (lower : Quoted W t E u d)
    (inB : Inside b t E u d) (ok : passes b = true) : Conclusions W (t+E) E u d := by
  obtain ⟨ts,tS,el,eh,uv,uV,dx,dX⟩ := narrow_inside init inB
  unfold passes at ok
  dsimp only at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with empty|yes
  · have h : (narrow b).T < (narrow b).t ∨ (narrow b).E < (narrow b).e ∨
        (narrow b).U < (narrow b).u ∨ (narrow b).D < (narrow b).d := of_decide_eq_true empty
    omega
  · exact test_grow yes (lower _ _ _ _ _ _ uV el dX ts tS eh) ts el uv dx

theorem check_sound (init : Initial t E u d) (lower : Quoted W t E u d)
    (inB : Inside b t E u d) {fuel : Nat} (ok : check fuel b = true) :
    Conclusions W (t+E) E u d := by
  induction fuel generalizing b with
  | zero => simp [check] at ok
  | succ fuel ih =>
    rw [check] at ok
    split at ok
    · exact passes_sound init lower inB (by assumption)
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      rcases split_inside inB with a|a
      · exact ih a left
      · exact ih a right

theorem alternatives {a b c f : Nat}
    (aOk : check a (first 1 4) = true) (bOk : check b (first 5 10) = true)
    (cOk : check c (first 11 18) = true) (fOk : check f (first 19 45) = true)
    (he : 2 ≤ E) (ue : u ≤ E) (eu : E ≤ 5*u) (ed : E ≤ d)
    (dt : d ≤ 5*t) (ut : u ≤ t) (ht : 21 ≤ t) (pop : t ≤ 45)
    (lower : Quoted W t E u d) :
    18266 ≤ 14*W+12*(t+E)+7*d ∨
    11803 ≤ 9*W+7*(t+E)+2*E+4*u+7*d ∨
    15900 ≤ 12*W+9*(t+E)+8*E+11*u+9*d ∨
    12458 ≤ 9*W+9*(t+E)+9*E+23*u+7*d ∨ 75 ≤ t+E := by
  by_cases high : 75 ≤ t+E
  · exact .inr (.inr (.inr (.inr high)))
  have init : Initial t E u d := ⟨ue,eu,ed,dt,ut,by omega⟩
  have cases : Conclusions W (t+E) E u d := by
    by_cases ua : u ≤ 4
    · exact check_sound init lower (by simp only [Inside,first]; omega) aOk
    by_cases ub : u ≤ 10
    · exact check_sound init lower (by simp only [Inside,first]; omega) bOk
    by_cases uc : u ≤ 18
    · exact check_sound init lower (by simp only [Inside,first]; omega) cOk
    exact check_sound init lower (by simp only [Inside,first]; omega) fOk
  rcases cases with a'|b'|c'|d'
  · exact .inl a'
  · exact .inr (.inl b')
  · exact .inr (.inr (.inl c'))
  · exact .inr (.inr (.inr (.inl d')))

#print axioms alternatives
end Erdos151.Order67.G11Core.Dynamic
