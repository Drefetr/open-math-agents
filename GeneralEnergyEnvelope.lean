import Order85EnergyEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four integer endpoints suffice to check the energy envelope. -/
namespace Order85EnergyEnvelope

theorem allows_of_sample {q j g n s e h : Nat} {base : Int}
    (lo : q+j ≤ h) (hn : h ≤ n) (fit : h*s ≤ g)
    (energy : base+8*(j : Int) ≤ valueAt h g s e) :
    allows q base j g n s e = true := by
  let low := q+j
  let hi := if s = 0 then n else min n (g/s)
  let pivot := g/(s+1)
  let c : Int := max 0 (5-(s : Int)-e)
  have c0 : 0 ≤ c := le_max_left _ _
  have hhi : h ≤ hi := by
    unfold hi
    split
    · exact hn
    · exact le_min hn ((Nat.le_div_iff_mul_le (by omega)).mpr fit)
  have hlow : low ≤ h := lo
  have emit (b : Nat) (mem : b ∈ [low,hi,pivot,pivot+1])
      (blo : low ≤ b) (bhi : b ≤ hi) (bound : valueAt h g s e ≤ valueAt b g s e) :
      allows q base j g n s e = true := by
    unfold allows
    exact List.any_eq_true.mpr ⟨b,mem,decide_eq_true ⟨blo,bhi,energy.trans bound⟩⟩
  have before (b : Nat) (hb : b ≤ pivot) :
      valueAt b g s e = ((e : Int)+c)*(b : Int) := by
    have mul := (Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mp hb
    have mul' : (b : Int)*((s : Int)+1) ≤ g := by exact_mod_cast mul
    rw [mul_add, mul_one] at mul'
    unfold valueAt
    change (b : Int)*e+c*min (b : Int) ((g : Int)-(b : Int)*s) = _
    rw [min_eq_left (by omega)]
    ring
  have after (b : Nat) (hb : pivot < b) :
      valueAt b g s e = ((e : Int)-c*s)*(b : Int)+c*g := by
    have mul := (Nat.div_lt_iff_lt_mul (by omega : 0 < s+1)).mp hb
    have mul' : (g : Int) < (b : Int)*((s : Int)+1) := by exact_mod_cast mul
    rw [mul_add, mul_one] at mul'
    unfold valueAt
    change (b : Int)*e+c*min (b : Int) ((g : Int)-(b : Int)*s) = _
    rw [min_eq_right (by omega)]
    ring
  by_cases hbefore : h ≤ pivot
  · let b := min hi pivot
    have hb : h ≤ b := le_min hhi hbefore
    have bp : b ≤ pivot := min_le_right _ _
    have bh : b ≤ hi := min_le_left _ _
    refine emit b ?_ (hlow.trans hb) bh ?_
    · by_cases order : hi ≤ pivot
      · simp [b,min_eq_left order]
      · simp [b,min_eq_right (show pivot ≤ hi by omega)]
    · rw [before _ hbefore,before _ bp]
      exact Int.mul_le_mul_of_nonneg_left (show (h : Int) ≤ b by omega) (by omega)
  · have hp : pivot < h := by omega
    by_cases rise : 0 ≤ (e : Int)-c*s
    · refine emit hi (by simp) (hlow.trans hhi) le_rfl ?_
      rw [after _ hp,after _ (by omega : pivot < hi)]
      have scaled := Int.mul_le_mul_of_nonneg_left (show (h : Int) ≤ hi by omega) rise
      linarith only [scaled]
    · let b := max low (pivot+1)
      have bh : b ≤ h := max_le hlow (by omega)
      have bp : pivot < b := by have := le_max_right low (pivot+1); omega
      refine emit b ?_ (le_max_left _ _) (bh.trans hhi) ?_
      · by_cases order : pivot+1 ≤ low
        · simp [b,max_eq_left order]
        · simp [b,max_eq_right (show low ≤ pivot+1 by omega)]
      · rw [after _ hp,after _ bp]
        have scaled := mul_le_mul_of_nonpos_left (show (b : Int) ≤ h by omega)
          (show (e : Int)-c*s ≤ 0 by omega)
        linarith only [scaled]

end Order85EnergyEnvelope
