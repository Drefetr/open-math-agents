import PriceLine19
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a price block to an ordinary valid WalkPrice
No global support or graph assumptions enter this implication.
-/

namespace Erdos151.Cap18.Q19
open GeneralLower.PaidDeletion.DirectBand
set_option maxHeartbeats 3000000

private theorem everyRow_mono {F G : CutRow → Bool} (h : everyRowAt 18 F = true)
    (imp : ∀ x, F x = true → G x = true) : everyRowAt 18 G = true := by
  simp only [everyRowAt,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  intro m hm
  rcases h m hm with one | next
  · exact .inl one
  right
  intro b hb a ha q hq
  obtain ⟨off,on⟩ := next b hb a ha q hq
  refine ⟨imp _ off,?_⟩
  exact on.imp_right (imp _)

namespace Line

/-- Clear the denominator k+19 in the price of the reserve. -/
def atSize (p : Line) (s k : Nat) : WalkPrice :=
  let l : Int := (k : Int)+19
  ⟨s, l*p.r, 2*((k : Int)+1)*(p.r+p.t), l*p.f, l*p.g, l*p.h,
    l*(p.v-2*p.t)+36*(p.r+p.t), l*p.u, l*p.w, p.active k, l*p.inactive s⟩

private theorem interpolate {A B C R v w i t j : Int} (il : i ≤ t) (iu : t ≤ j)
    (lhs : (i+19)*A+B*(2*(i+1)*C+36*R) ≤ v+w*i)
    (rhs : (j+19)*A+B*(2*(j+1)*C+36*R) ≤ v+w*j) :
    (t+19)*A+B*(2*(t+1)*C+36*R) ≤ v+w*t := by
  rcases il.eq_or_lt with eq | lt
  · exact eq ▸ lhs
  apply (mul_le_mul_iff_right₀ (show 0 < j-i by omega)).mp
  linarith only [mul_le_mul_of_nonneg_left lhs (show 0 ≤ j-t by omega),
    mul_le_mul_of_nonneg_left rhs (show 0 ≤ t-i by omega)]

private theorem active_case {p : Line} {x : CutRow} {s k : Nat}
    (on : x.live = true) (il : p.left ≤ k) (iu : k ≤ p.right)
    (lhs : p.insideRow p.left x = true) (rhs : p.insideRow p.right x = true) :
    (p.atSize s k).test 18 134 bill18 x = true := by
  dsimp only [insideRow,active] at lhs rhs
  have lhs := of_decide_eq_true lhs
  have rhs := of_decide_eq_true rhs
  have bound := interpolate (show (p.left : Int) ≤ k by omega)
    (show (k : Int) ≤ p.right by omega) lhs rhs
  simp only [atSize,WalkPrice.test,active,CutRow.count,on,if_true,decide_eq_true_eq]
  have rev : x.inactiveAt bill18 s = x.inactiveAt bill18 p.anchor := by
    simp [CutRow.inactiveAt,CutRow.inactiveCharge,on]
  have hit : x.hitAt bill18 18 s = x.hitAt bill18 18 p.anchor := by
    simp [CutRow.hitAt,CutRow.hitCharge,on]
  rw [rev,hit]
  linarith only [bound]

/-- Each inactive row changes by at most four per lost target. -/
private theorem lipschitz (x : CutRow) (s a : Nat) :
    x.inactiveAt bill18 s ≤ x.inactiveAt bill18 a + 4*((a-s : Nat) : Int) ∧
    x.hitAt bill18 18 s ≤ x.hitAt bill18 18 a + 4*((a-s : Nat) : Int) := by
  constructor
  · unfold CutRow.inactiveAt CutRow.inactiveCharge
    split <;> omega
  · unfold CutRow.hitAt CutRow.hitCharge
    dsimp only
    split <;> omega

private theorem inactive_case {p : Line} {x : CutRow} {s k : Nat}
    (off : x.live = false) (g : 0 ≤ p.g) (h : 0 ≤ p.h)
    (old : p.outsideRow x = true) :
    (p.atSize s k).test 18 134 bill18 x = true := by
  obtain ⟨rev,hit⟩ := lipschitz x s p.anchor
  simp only [outsideRow,decide_eq_true_eq] at old
  have bound : p.r*x.width + p.f*x.activeAt bill18 134 +
      p.g*x.inactiveAt bill18 s + p.h*x.hitAt bill18 18 s +
      p.u*x.bareFlow + p.w*x.markFlow ≤ p.inactive s := by
    unfold inactive
    linarith only [old,mul_le_mul_of_nonneg_left rev g,mul_le_mul_of_nonneg_left hit h]
  simp only [atSize,WalkPrice.test,CutRow.count,CutRow.excess,CutRow.reserve,off,
    Bool.false_eq_true,if_false,decide_eq_true_eq]
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (k : Int)+19 by omega)]

theorem atSize_valid {p : Line} (ok : p.valid = true) (s k : Nat)
    (il : p.left ≤ k) (iu : k ≤ p.right) :
    (p.atSize s k).valid 18 134 bill18 = true := by
  obtain ⟨signs,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,f,g,h⟩ := of_decide_eq_true signs
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,everyRow_mono test ?_⟩
  · have pos : 0 ≤ (k : Int)+19 := by omega
    exact ⟨mul_nonneg pos f,mul_nonneg pos g,mul_nonneg pos h⟩
  intro x hx
  unfold check at hx
  cases e : x.live with
  | true =>
    simp only [e,if_true,Bool.and_eq_true] at hx
    exact active_case e il iu hx.1 hx.2
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at hx
    exact inactive_case e g h hx

end Line

namespace Block
private theorem inside_ok {x : CutRow} {p : Block} {k : Nat}
    (on : x.live = true) (hd : x.d ≤ 18) (hb : x.b ≤ 10) (hq : 8 ≤ x.q)
    (ok : p.insideRow k x = true) : p.line.insideRow k x = true := by
  dsimp only [Block.insideRow] at ok
  have h := Nat.cast_le (α := Int) |>.mpr (of_decide_eq_true ok)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one,Nat.cast_sub (show x.d ≤ 133 by omega), Nat.cast_sub hb, Nat.cast_sub hq] at h
  dsimp only [Line.insideRow]
  apply decide_eq_true
  simp only [line,Line.active,CutRow.width,CutRow.reserve,CutRow.activeAt,
    CutRow.activeCharge,CutRow.count,CutRow.inactiveAt,CutRow.inactiveCharge,
    CutRow.hitAt,CutRow.hitCharge,CutRow.excess,CutRow.bareFlow,CutRow.markFlow,
    on,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h]

private theorem outside_ok {x : CutRow} {p : Block}
    (off : x.live = false) (enough : x.a+x.q ≤ p.anchor)
    (ok : p.outsideRow x = true) : p.line.outsideRow x = true := by
  let y := p.anchor-x.a-x.q
  let D := 18-x.d
  let miss := (3+D)*(2+D)*(1+D)/6 - 1
  let cost := bill18 x.d x.b
  have rev : x.inactiveAt bill18 p.anchor =
      x.inactiveRaw + 2*(x.b : Int) - (2*x.unused+x.q+(4*y+2*x.b-cost) : Nat) := by
    unfold CutRow.inactiveAt CutRow.inactiveCharge
    rw [if_neg (by simp [off])]
    dsimp [y,cost]
    omega
  have hit : x.hitAt bill18 18 p.anchor =
      (x.inactiveRaw : Int) - (x.q+max (4*y-cost) (2*(y-miss)) : Nat) := by
    unfold CutRow.hitAt CutRow.hitCharge
    dsimp only
    rw [if_neg (by simp [off])]
    dsimp [y,cost,miss,D]
    omega
  dsimp only [Block.outsideRow] at ok
  have h := Nat.cast_le (α := Int) |>.mpr (of_decide_eq_true ok)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  unfold Line.outsideRow
  apply decide_eq_true
  simp only [line,CutRow.width,CutRow.bareFlow,CutRow.markFlow,CutRow.activeAt,
    CutRow.activeCharge,CutRow.count,off,Bool.false_eq_true,if_false,rev,hit,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [y,cost,D,miss] at *
  linarith only [h]

theorem line_valid {p : Block} (ok : p.valid = true) : p.line.valid = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,everyRow_mono (F := p.check) ok ?_⟩
  · dsimp [line]
    omega
  intro x hx
  unfold check at hx
  unfold Line.check
  cases e : x.live with
  | true =>
    simp only [e,if_true,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    obtain ⟨⟨hd,hb,hq⟩,l,r⟩ := hx
    exact ⟨inside_ok e hd hb hq l,inside_ok e hd hb hq r⟩
  | false =>
    simp only [e,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    exact outside_ok e hx.1 hx.2

end Block
end Erdos151.Cap18.Q19
