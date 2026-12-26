import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integer recurrence with free literal cap, order floor and excess floor.
The two branches use the same induction. A strict decrease in the true
live order pays for the discounts at the end. -/
namespace Erdos151.Adaptive
set_option maxHeartbeats 3600000

variable {C q : Nat} {β : Int}

def loss (C : Nat) (β : Int) : Int := max 0 (C-β)

def branch (C q : Nat) (β b : Int) : Nat → Nat → Int
  | s, 0 =>
    let l : Int := q
    let A := 4*(C:Int)-16
    if b = β then l*A+2*l*β
    else l*A+(2*l+2)*b-4*l*(C-8:Int)+2*l*b/(s:Int)
  | s, k+1 =>
    let l : Int := k+1+(q:Int)
    let S : Int := s
    let B := b+8*((k:Int)+1)
    (4*(C:Int)-16)*l +
      (l*branch C q β b (s-1) k + 2*((q:Int)-1)*((S+l)*B+8*l*S)/S)/(l-1)

def payment (C q : Nat) (β : Int) (s k : Nat) : Int :=
  let l := (k:Int)+(q:Int)
  let gap := s-(k+q)
  min (branch C q β β s k) (branch C q β (β+8) s k) -
    2*((q:Int)-1)*((C:Int)-8)*(min k (gap/11) : Nat) -
    4*l*loss C β*(min k (gap/(q-1)) : Nat)

def Account (C q : Nat) (β : Int) (s r k : Nat) (E M P : Int) : Prop :=
  ∃ (b U : Int) (L T : Nat),
    (b = β ∨ b = β+8) ∧ 0 ≤ U ∧ L ≤ k ∧ T ≤ k ∧
    11*L+k+q ≤ r ∧ (q-1)*T+k+q ≤ r ∧
    b+8*k+U ≤ E ∧ 2*U ≤ E-(b+8*k)+(C-8:Int)*L ∧
    branch C q β b s k ≤ ((k:Int)+q)*P + 2*(k+1:Int)*M + 4*((q:Int)-1)*U +
      4*((k:Int)+q)*loss C β*T + 2*((q:Int)-1)*(b+8*k)

theorem Account.finish {s k : Nat} {E M P : Int}
    (hq : 2 ≤ q) (hc : 8 ≤ C) (led : Account C q β s s k E M P) :
    q+k ≤ s ∧ β+8*(k:Int) ≤ E ∧
      payment C q β s k ≤ ((k:Int)+q)*P + 2*(k+1:Int)*M + 2*((q:Int)-1)*E := by
  obtain ⟨b,U,L,T,hb,hu,lk,tk,hL,hT,h1,h2,h3⟩ := led
  have lp : (L:Int) ≤ (min k ((s-(k+q))/11) : Nat) := by omega
  have tp : (T:Int) ≤ (min k ((s-(k+q))/(q-1)) : Nat) := by
    apply Int.ofNat_le.mpr
    exact le_min tk ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega))
  have np : 0 ≤ (q:Int)-1 := by omega
  have nc : 0 ≤ (C:Int)-8 := by omega
  have nl : 0 ≤ loss C β := le_max_left _ _
  have a := mul_le_mul_of_nonneg_left lp (show 0 ≤ 2*((q:Int)-1)*(C-8) by positivity)
  have t := mul_le_mul_of_nonneg_left tp (show 0 ≤ 4*((k:Int)+q)*loss C β by positivity)
  have m : min (branch C q β β s k) (branch C q β (β+8) s k) ≤ branch C q β b s k := by
    rcases hb with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨by omega,by omega,?_⟩
  unfold payment
  dsimp only
  linarith only [a,t,m,h3,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*((q:Int)-1) by omega)]

theorem mean_bound {l r s E M g e : Int}
    (pos : 0 < l) (lo : l ≤ r) (hi : r ≤ s) (en : 0 ≤ E)
    (reserve : 2*E ≤ M) (pick : r*(g-e) ≤ M-3*E) :
    s*l*(g-e) ≤ s*(M-2*E)-l*E := by
  have hp : 0 < r := by omega
  apply (mul_le_mul_iff_right₀ hp).mp
  have h1 := mul_le_mul_of_nonneg_left pick (show 0 ≤ s*l from mul_nonneg (by omega) (by omega))
  have h2 := mul_nonneg (show 0 ≤ s*(r-l) from mul_nonneg (by omega) (by omega))
    (show 0 ≤ M-2*E by omega)
  have h3 := mul_nonneg (show 0 ≤ l*(s-r) from mul_nonneg (by omega) (by omega)) en
  linarith only [h1,h2,h3]

theorem stop_short {s r : Nat} {E M t : Int} (sz : q ≤ r)
    (en : β ≤ E) (least : (q:Int)*t ≤ M-E) :
    Account C q β s r 0 E M (4*(C:Int)-16-2*t) := by
  refine ⟨β,0,0,0,Or.inl rfl,by decide,le_rfl,le_rfl,by simp [sz],by simp [sz],?_,?_,?_⟩
  · simpa
  · simp; omega
  · simp only [branch,if_true,Nat.cast_zero]
    linarith only [least,en,mul_le_mul_of_nonneg_left en (Int.natCast_nonneg q)]

theorem stop_second {s r : Nat} {E M g e : Int} (hq : 2 ≤ q) (sz : q ≤ r) (bound : r ≤ s)
    (en : β+8 ≤ E) (lim : e ≤ (C:Int)-8)
    (least : (s:Int)*q*(g-e) ≤ s*(M-2*E)-q*E) :
    Account C q β s r 0 E M (4*(C:Int)-16-2*(g+e)) := by
  refine ⟨β+8,0,0,0,Or.inr rfl,by decide,le_rfl,le_rfl,by simp [sz],by simp [sz],?_,?_,?_⟩
  · simpa
  · simp; omega
  simp only [branch,if_neg (show β+8 ≠ β by omega),Nat.cast_zero]
  have sp : (0:Int) < s := by omega
  apply (mul_le_mul_iff_right₀ sp).mp
  have d := Int.ediv_mul_le (2*(q:Int)*(β+8)) sp.ne'
  have h1 := mul_le_mul_of_nonneg_left en (show (0:Int) ≤ 4*s+2*q by omega)
  have h2 := mul_le_mul_of_nonneg_left lim (show (0:Int) ≤ 4*s*q by positivity)
  linarith only [d,h1,h2,least]

private theorem balance {l a s M M' E B U g e f D : Int}
    (ll : a+1 ≤ l) (ap : 0 ≤ a) (sp : 0 < s) (ep : 0 ≤ e) (fp : 0 ≤ f)
    (clip : e ≤ f+D) (dp : 0 ≤ D)
    (least : s*l*(g-e) ≤ s*(M-2*E)-l*E)
    (energy : B+U+f ≤ E) (up : 0 ≤ U)
    (reserve : M'+g+2*e ≤ M) :
    2*a*((s+l)*B+8*l*s) ≤
      s*((l-1)*(-2*l*(g+e)+2*(l-a)*M+4*a*(U+f)+4*l*D+2*a*B) -
         l*(2*(l-a-1)*M'+4*a*U+2*a*(B-8))) := by
  have lp : 0 ≤ l := by omega
  have hp : 0 ≤ l-a-1 := by omega
  have r := mul_le_mul_of_nonneg_left reserve (show 0 ≤ s*l*(l-a-1) by positivity)
  have y := mul_le_mul_of_nonneg_left energy (show 0 ≤ a*(2*s+l) by positivity)
  have u := mul_nonneg (show 0 ≤ a*l by positivity) (add_nonneg up fp)
  have k := mul_nonneg (show 0 ≤ s*l*(l-a-1) by positivity) (show 0 ≤ e+2*D by omega)
  have z := mul_le_mul_of_nonneg_left clip (show 0 ≤ a*s*l by positivity)
  linarith only [r,y,u,k,z,mul_le_mul_of_nonneg_left least ap]

theorem step {s r n k : Nat} {E E' M M' P g e f : Int} {a t : Nat}
    (hq : 2 ≤ q) (sz : k+1+q ≤ r) (bound : r ≤ s)
    (en : 0 ≤ E) (res : 2*E ≤ M)
    (ep : 0 ≤ e) (fp : 0 ≤ f) (clip : e ≤ f+loss C β*t)
    (pick : (r:Int)*(g-e) ≤ M-3*E)
    (reserve : M'+g+2*e ≤ M)
    (drop : E'+8+f ≤ E) (strong : E'+8+2*f ≤ E + (C-8:Int)*a)
    (al : a ≤ 1) (tl : t ≤ 1)
    (tail : Account C q β (s-1) n k E' M' P)
    (countL : n+11*a+1 ≤ r)
    (countT : n+(q-1)*t+1 ≤ r) :
    Account C q β s r (k+1) E M ((4*(C:Int)-16-2*(g+e))+P) := by
  obtain ⟨b,U,L,T,hb,up,lk,tk,hL,hT,h1,h2,h3⟩ := tail
  refine ⟨b,U+f,L+a,T+t,hb,by omega,by omega,by omega,by omega,?_,by omega,?_,?_⟩
  · rw [Nat.mul_add]; omega
  · push_cast
    linarith only [h2,strong]
  let l : Int := k+1+(q:Int)
  let B := b+8*((k:Int)+1)
  let A := (q:Int)-1
  have ll : A+1 ≤ l := by unfold l A; omega
  have ap : 0 ≤ A := by unfold A; omega
  have sp : (0:Int) < s := by omega
  have lp : 0 < l-1 := by unfold l; omega
  have least := mean_bound (l := l) (s := s) (by omega)
    (by unfold l; omega) (by omega) en res pick
  have bal := balance (l := l) (s := s) (B := B) (U := U) ll ap sp ep fp clip
    (mul_nonneg (le_max_left _ _) (Int.natCast_nonneg _)) least
    (by unfold B; omega) up reserve
  have rd := Int.ediv_mul_le (2*A*(((s:Int)+l)*B+8*l*s)) sp.ne'
  let d := 2*A*(((s:Int)+l)*B+8*l*s)/s
  have div : d ≤ (l-1)*(-2*l*(g+e)+2*(l-A)*M+4*A*(U+f)+4*l*(loss C β*t)+2*A*B) -
         l*(2*(l-A-1)*M'+4*A*U+2*A*(B-8)) := by
    apply (mul_le_mul_iff_right₀ sp).mp
    rw [mul_comm (s:Int) d]
    exact rd.trans bal
  have br := Int.ediv_mul_le (l*branch C q β b (s-1) k+d) lp.ne'
  have ih := mul_le_mul_of_nonneg_left h3 (show 0 ≤ l by omega)
  rw [branch]
  change (4*(C:Int)-16)*l + (l*branch C q β b (s-1) k+d)/(l-1) ≤ _
  apply (mul_le_mul_iff_left₀ lp).mp
  rw [add_mul]
  push_cast
  dsimp only [A,B,l] at div br ih ⊢
  linarith only [br,div,ih]

end Erdos151.Adaptive
