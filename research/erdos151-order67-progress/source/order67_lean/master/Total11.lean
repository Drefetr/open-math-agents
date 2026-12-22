import order67_lean.master.Overlap11
import order67_lean.master.PricesEleven

/-! Summing the two local bills. The cross terms cancel by symmetry,
and the six overlap terms give nonnegative contributions. -/
namespace Erdos151.Order67.Master.ElevenLP
open Reduction Exterior41 PathRank

noncomputable def bill (Q : Host) (L H : Set67)
    (w : Int → Int → Int → Int → Int → Int → Int → Int) (x : V) : Int :=
  w (count L) (count H) (degC Q L x) (degC Q H x)
    (edges (cut Q (atN Q L x))) (edges (cut Q (atN Q H x))) (tr Q L H x)

private theorem plus (S : Set67) (a b : V → Int) :
    subtotal S (fun x => a x + b x) = subtotal S a + subtotal S b := by
  unfold subtotal
  rw [← total_add]
  exact total_congr fun x => by by_cases h : S x <;> simp [keep,h]

private theorem minus (S : Set67) (a b : V → Int) :
    subtotal S (fun x => a x - b x) = subtotal S a - subtotal S b := by
  unfold subtotal
  rw [← total_sub]
  exact total_congr fun x => by by_cases h : S x <;> simp [keep,h]

private theorem times (S : Set67) (k : Int) (a : V → Int) :
    subtotal S (fun x => k * a x) = k * subtotal S a := by
  unfold subtotal
  rw [← total_mul]
  exact total_congr fun x => by by_cases h : S x <;> simp [keep,h]

private theorem constant (S : Set67) (k : Int) :
    subtotal S (fun _ => k) = (count S : Int) * k := total_keep S k

private theorem swap (Q : Host) (S T : Set67) :
    tr Q T S = tr Q S T := funext fun _ => mass_symm _ _ _

private theorem twice (Q : Host) (S : Set67) (x : V) :
    2 * (edges (cut Q (atN Q S x)) : Int) = tr Q S S x := (mass_eq _ _).symm

private theorem price (Q : Host) (X Y C : Set67) (k : Nat) :
    (k:Int) * subtotal X (fun x => (degC Q C x - (count C : Int)) * degC Q Y x) -
    (k:Int) * subtotal X (tr Q Y C) +
    (k:Int) * subtotal Y (fun y => degC Q X y * degC Q C y) ≤ 0 := by
  have a := Int.mul_le_mul_of_nonneg_left (overlap Q X Y C) (Int.natCast_nonneg k)
  rw [Int.mul_zero,minus,Int.mul_add,Int.mul_sub] at a
  exact a

set_option maxHeartbeats 1400000 in
theorem budget (Q : Host) (L H : Set67) (p : Rates) :
    (count L : Int)*p.u + (count H : Int)*p.v - (p.cap:Int)*mass Q L L ≤
    subtotal L (bill Q L H (light p)) + subtotal H (bill Q L H (heavy p)) := by
  have llL := price Q L L L p.llL
  have llH := price Q L L H p.llH
  have hhL := price Q H H L p.hhL
  have hhH := price Q H H H p.hhH
  have lhL := price Q L H L p.lhL
  have lhH := price Q H L H p.lhH
  rw [swap Q L H] at hhL lhL
  have cycL := cyclic Q L H L
  have cycH := cyclic Q H L H
  rw [swap Q L H] at cycL
  unfold bill
  simp only [light,heavy,twice,plus,minus,times,constant,sides,mass_symm Q H L,
    ← cycL,← cycH,Int.mul_add,Int.mul_sub]
  omega

#print axioms budget
end Erdos151.Order67.Master.ElevenLP
