import Order67G11TideWin

/-! At the initial step the original excess E can be larger than the
internal excess e. A quote must hold over the whole legal interval for e. -/
namespace Erdos151.Order67.G11Core.Tide

def Initial (t E D u : Nat) : Prop :=
  21 ≤ t ∧ t ≤ 43 ∧ u ≤ t ∧ u ≤ E ∧ E ≤ 5*u ∧ 8 ≤ E ∧ 14*t ≤ 48*E ∧
  2*t ≤ 10*u+E ∧ t+E ≤ 99 ∧ E ≤ D ∧ D ≤ 5*t ∧ (E ≤ 9 → 5 ≤ u)

def Quoted (t E D u v : Nat) : Prop :=
  ∀ e, e ≤ E → Legal u 0 t e D → Win u 0 t e D v

def Reach (t E D u : Nat) : Prop :=
  ∃ v, Quoted t E D u v ∧
    (32446 ≤ 25*v+31*E+10*u+6*D ∨
     39806 ≤ 30*v+23*(t+E)+12*E+18*u+18*D ∨
     33132 ≤ 25*v+13*(t+E)+20*E+17*u+15*D ∨
     40826 ≤ 30*v+20*(t+E)+36*E+17*u+22*D)

structure Start where
  t : Nat
  T : Nat
  e : Nat
  E : Nat
  d : Nat
  D : Nat
  u : Nat
  U : Nat
  deriving Inhabited

namespace Start

def narrow (s : Start) : Start :=
  let tl := max (max s.t ((s.d+4)/5)) (max s.u 21)
  let el := max (max (if s.U ≤ 4 then 10 else 8) s.e) (max s.u (max (2*tl-10*s.U) ((14*tl+47)/48)))
  let eh := min (min s.E (99-tl)) (min (5*s.U) s.D)
  let th := min (min s.T (99-el)) (min 43 (min ((eh+10*s.U)/2) (48*eh/14)))
  let ul := max s.u (max ((el+4)/5) ((2*tl+9-eh)/10))
  let uh := min s.U (min th eh)
  ⟨tl,th,el,eh,max s.d el,min s.D (5*th),ul,uh⟩

def empty (s : Start) : Bool :=
  decide (s.e > s.E ∨ s.t > s.T ∨ s.u > s.U ∨ s.d > s.D)

def target (s : Start) : Nat :=
  min ((32446+24-(31*s.e+10*s.u+6*s.d))/25)
    (min ((39806+29-(23*(s.t+s.e)+12*s.e+18*s.u+18*s.d))/30)
      (min ((33132+24-(13*(s.t+s.e)+20*s.e+17*s.u+15*s.d))/25)
        ((40826+29-(20*(s.t+s.e)+36*s.e+17*s.u+22*s.d))/30)))

def quote (s : Start) : Cell := ⟨0,s.t,s.T,8,s.E,s.U,s.D,s.target⟩

def Inside (s : Start) (t E D u : Nat) : Prop :=
  s.t ≤ t ∧ t ≤ s.T ∧ s.e ≤ E ∧ E ≤ s.E ∧ s.d ≤ D ∧ D ≤ s.D ∧ s.u ≤ u ∧ u ≤ s.U

def Covers (s : Start) : Prop :=
  ∀ ⦃t E D u⦄, Initial t E D u → s.Inside t E D u → Reach t E D u

theorem of_paid {s : Start} (h : Paid s.quote) : s.Covers := by
  intro t E D u _ inside
  obtain ⟨ht,hT,he,hE,hd,hD,hu,hU⟩ := inside
  refine ⟨s.target,?_,?_⟩
  · intro e bound ok
    exact h hU ht hT ok.minimum (Nat.le_trans bound hE) hD (Nat.le_refl _) ok
  · unfold target
    omega

theorem Inside.narrow {s : Start} {t E D u : Nat} (h : s.Inside t E D u)
    (init : Initial t E D u) : s.narrow.Inside t E D u := by
  unfold Initial at init
  unfold Inside at h
  unfold Start.narrow
  dsimp only
  generalize h₁ : max (max s.t ((s.d+4)/5)) (max s.u 21) = tl
  have htl : tl ≤ t := by omega
  generalize h₂ : max (max (if s.U ≤ 4 then 10 else 8) s.e) (max s.u (max (2*tl-10*s.U) ((14*tl+47)/48))) = el
  have hel : el ≤ E := by split at h₂ <;> omega
  generalize h₃ : min (min s.E (99-tl)) (min (5*s.U) s.D) = eh
  have heh : E ≤ eh := by omega
  generalize h₄ : min (min s.T (99-el)) (min 43 (min ((eh+10*s.U)/2) (48*eh/14))) = th
  have hth : t ≤ th := by omega
  simp only [Inside]
  exact ⟨htl,hth,hel,heh,by omega,by omega,by omega,by omega⟩

theorem of_narrow {s : Start} (h : s.narrow.Covers) : s.Covers := by
  intro t E D u init mem
  exact h init (mem.narrow init)

theorem of_empty {s : Start} (h : s.empty = true) : s.Covers := by
  intro t E D u _ mem
  unfold empty at h
  have := of_decide_eq_true h
  unfold Inside at mem
  omega

theorem cut_t {s : Start} (k : Nat) (left : Start.Covers {s with T := k})
    (right : Start.Covers {s with t := k+1}) : s.Covers := by
  intro t E D u init mem
  unfold Inside at mem
  by_cases h : t ≤ k
  · exact left init (by simp only [Inside]; omega)
  · exact right init (by simp only [Inside]; omega)

theorem cut_e {s : Start} (k : Nat) (left : Start.Covers {s with E := k})
    (right : Start.Covers {s with e := k+1}) : s.Covers := by
  intro t E D u init mem
  unfold Inside at mem
  by_cases h : E ≤ k
  · exact left init (by simp only [Inside]; omega)
  · exact right init (by simp only [Inside]; omega)

theorem cut_d {s : Start} (k : Nat) (left : Start.Covers {s with D := k})
    (right : Start.Covers {s with d := k+1}) : s.Covers := by
  intro t E D u init mem
  unfold Inside at mem
  by_cases h : D ≤ k
  · exact left init (by simp only [Inside]; omega)
  · exact right init (by simp only [Inside]; omega)

theorem cut_u {s : Start} (k : Nat) (left : Start.Covers {s with U := k})
    (right : Start.Covers {s with u := k+1}) : s.Covers := by
  intro t E D u init mem
  unfold Inside at mem
  by_cases h : u ≤ k
  · exact left init (by simp only [Inside]; omega)
  · exact right init (by simp only [Inside]; omega)

def left (s : Start) (j k : Nat) : Start :=
  match j with
  | 0 => {s with T := k}
  | 1 => {s with E := k}
  | 2 => {s with D := k}
  | _ => {s with U := k}

def right (s : Start) (j k : Nat) : Start :=
  match j with
  | 0 => {s with t := k+1}
  | 1 => {s with e := k+1}
  | 2 => {s with d := k+1}
  | _ => {s with u := k+1}

theorem cut {s : Start} (j k : Nat) (lhs : (s.left j k).Covers) (rhs : (s.right j k).Covers) :
    s.Covers := by
  match j with
  | 0 => exact cut_t k lhs rhs
  | 1 => exact cut_e k lhs rhs
  | 2 => exact cut_d k lhs rhs
  | _+3 => exact cut_u k lhs rhs

end Start

def firstStart : Start := ⟨21,43,8,78,8,215,3,43⟩

theorem first_reach (cover : firstStart.Covers) :
    ∀ {t E D u}, Initial t E D u → Reach t E D u := by
  intro t E D u init
  apply cover init
  simp only [Start.Inside,firstStart]
  unfold Initial at init
  omega

#print axioms Start.of_paid
#print axioms Start.of_narrow
#print axioms Start.of_empty
#print axioms Start.cut
#print axioms first_reach
end Erdos151.Order67.G11Core.Tide
