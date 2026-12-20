import order67_lean.master.PricesEleven
import order67_lean.master.LightEleven

/-! Reduce a genuine link row to an entry of the finite price check.
Degrees at least ten share the weaker degree-ten bounds. -/
namespace Erdos151.Order67.Master.ElevenLP

variable {p : Rates} {f t : Nat} {free : Bool} {lim : Int}
variable {d l h a b c : Int}

private theorem rising (good : Valid p f t free lim) {C : Int} (le : c ≤ C) :
    score p f t d l h a b c ≤ score p f t d l h a b C := by
  unfold score
  split
  · have pay := Int.mul_le_mul_of_nonneg_left le good.upL
    unfold light
    simp only [Int.add_mul,Int.mul_sub,Int.mul_add] at pay ⊢
    omega
  have pay := Int.mul_le_mul_of_nonneg_left le good.upH
  unfold heavy
  simp only [Int.add_mul,Int.mul_sub,Int.mul_add] at pay ⊢
  omega

def Permitted (f t : Nat) (free : Bool) (d l h a b c : Int) : Prop :=
  8 ≤ d ∧ 0 ≤ l ∧ 0 ≤ h ∧ l+h ≤ d ∧ l+h ≤ 10 ∧
  (if d = 8 then l < f ∧ h ≤ t else l ≤ f ∧ h < t) ∧
  (free = true → d = 8 → a = 0) ∧
  (d = 8 → h = 2 → c ≤ l+2 ∧ (0 < b → c ≤ l)) ∧
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 4*a ≤ l*l ∧ 4*b ≤ h*h ∧ c ≤ l*h ∧
  4*(a+b+c) ≤ (l+h)*(l+h) ∧ (d=8 → 2*a ≤ l) ∧
  (d=8 → a+b+c+2*l ≤ (l+h-5)*(l+h-5)+14) ∧
  (d=8 → 6 ≤ l+h → a+b+c ≤ 2*(l+h)-4) ∧
  (d=9 → a+b+c+2*l ≤ (l+h-6)*(l+h-6)+18) ∧ (d=8 → 2*b+c ≤ 4*h)

private theorem restrict (ok : Permitted f t free d l h a b c) :
    Permitted f t free (min d 10) l h a b c := by
  by_cases small : d ≤ 10
  · rwa [Int.min_eq_left small]
  rw [Int.min_eq_right (by omega : 10 ≤ d)]
  unfold Permitted at ok ⊢
  simp only [if_neg (show ¬ d = 8 by omega)] at ok
  simp only [if_neg (show ¬ (10:Int) = 8 by decide)]
  omega

private theorem cap (ok : Permitted f t free d l h a b c) :
    c ≤ roof d l h a b := by
  unfold Permitted at ok
  dsimp only [roof,base]
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
private theorem finite (good : Valid p f t free lim) (ok : Permitted f t free d l h a b c)
    (hi : d ≤ 10) :
    score p f t d l h a b c ≤ scale*(2*d-8-l-h) := by
  have bound := cap ok
  unfold Permitted at ok
  let r := (d-8).toNat
  have rd : 8+(r:Int) = d := by unfold r; omega
  have rz : r = 0 ↔ d = 8 := by unfold r; omega
  have ll : (l.toNat:Int) = l := by omega
  have hh : (h.toNat:Int) = h := by omega
  have aa : (a.toNat:Int) = a := by omega
  have bb : (b.toNat:Int) = b := by omega
  have i : l.toNat < if r=0 then f else f+1 := by
    split_ifs <;> split at ok <;> omega
  have j : h.toNat < if r=0 then t+1 else t := by
    split_ifs <;> split at ok <;> omega
  have u : a.toNat < (if r=0 then
      (if free then 0 else min (l.toNat*l.toNat/4) (l.toNat/2)) else l.toNat*l.toNat/4)+1 := by
    have eq : ((l.toNat*l.toNat:Nat):Int) = l*l := by rw [Int.natCast_mul,ll]
    have aa' : a.toNat ≤ l.toNat*l.toNat/4 := by omega
    split
    · next low =>
      have d8 := rz.mp low
      by_cases b : free = true
      · have z := ok.2.2.2.2.2.2.1 b d8
        rw [if_pos b,z]; simp
      rw [if_neg b]
      omega
    omega
  have w : b.toNat < h.toNat*h.toNat/4+1 := by
    have eq : ((h.toNat*h.toNat:Nat):Int) = h*h := by rw [Int.natCast_mul,hh]
    omega
  have row := List.all_eq_true.mp good.check r (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp row _ (List.mem_range.mpr i)
  have row := List.all_eq_true.mp row _ (List.mem_range.mpr j)
  rw [Bool.or_eq_true,decide_eq_true_eq] at row
  rcases row with no|row
  · omega
  have row := List.all_eq_true.mp row _ (List.mem_range.mpr u)
  have row := of_decide_eq_true (List.all_eq_true.mp row _ (List.mem_range.mpr w))
  rw [rd,ll,hh,aa,bb] at row
  exact Int.le_trans (rising good bound) (row.resolve_left (by omega))

theorem charge (good : Valid p f t free lim) (ok : Permitted f t free d l h a b c) :
    score p f t d l h a b c ≤ scale*(2*d-8-l-h) := by
  have z := finite good (restrict ok) (by omega)
  have eq : min d 10 = 8 ↔ d = 8 := by omega
  simp only [score,eq] at z ⊢
  unfold scale at z ⊢
  omega

end Erdos151.Order67.Master.ElevenLP
