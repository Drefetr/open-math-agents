import order67_lean.master.Prices29E32
import order67_lean.master.Prices29E40
import order67_lean.master.Prices29E48

/-! The unweighted comparisons at 29 highs. Apply each price directly
to the three live moments. Its hypothetical cut is replaced by the
actual payment, so the other columns can be used across all slices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

/-- The constant terms include all defect allowances except the cut.
The proof below checks each against its book by kernel evaluation. -/
def price29 (t e d L : Int) : Bool :=
  decide (172173944151 + 3900000000 * L < 744978637 * t + 6454500419 * e + 2558612298 * d) ||
  decide (270356844912 + 3900000000 * L < 2516510225 * t + 6100469325 * e + 3900000000 * d) ||
  decide (333107014216 + 3900000000 * L < 2667429248 * t + 3435430431 * e + 7800000000 * d)

theorem price29_mono {t e d L t' e' d' L' : Int} (p : price29 t e d L = true)
    (ht : t ≤ t') (he : e ≤ e') (hd : d ≤ d') (hl : L' ≤ L) :
    price29 t' e' d' L' = true := by
  simp only [price29,Bool.or_eq_true,decide_eq_true_eq] at p ⊢
  omega

variable {G : Host} {r : V → Nat} {loss : Int}

private theorem unweighted_cap (k : K4Free G) (cap : Cap G) (eq : highCount G = 29)
    (L : Links G r) (src : Inputs L) (paid : 3 * (1336 - loss) ≤ width3 G r)
    {c : Book} (cols : Checked c) (priv : PrivOK c) (hi : c.H = 29)
    (slice : c.slice = true) (plain : c.weighted = false) (base29 : Int)
    (check : c.f.correction - c.f.cut - (c.rhs - c.one) - scale * (39 * 1336) = base29) :
    livePrice c G ≤ base29 + 3900000000 * loss := by
  rw [← check]
  have bound := price_bound k cap (eq.trans hi.symm) L src cols priv
  have v : LowerPrices.value c G r = 13 * width3 G r := by
    unfold LowerPrices.value width3
    simp [points,slice,plain,key,total_mul]
  rw [v] at bound
  unfold scale at bound ⊢
  omega

theorem price29_false (k : K4Free G) (cap : Cap G) (eq : highCount G = 29)
    (L : Links G r) (src : Inputs L) (paid : 3 * (1336 - loss) ≤ width3 G r)
    (p : price29 (supportSize G) (exc (J G)) (debt G) loss = true) : False := by
  simp only [price29,Bool.or_eq_true,decide_eq_true_eq] at p
  rcases p with (h|h)|h
  · exact Int.not_lt_of_ge
      (unweighted_cap k cap eq L src paid p29_e32_checked p29_e32_private rfl rfl rfl
        172173944151 (by decide +kernel)) h
  · exact Int.not_lt_of_ge
      (unweighted_cap k cap eq L src paid p29_e40_checked p29_e40_private rfl rfl rfl
        270356844912 (by decide +kernel)) h
  · exact Int.not_lt_of_ge
      (unweighted_cap k cap eq L src paid p29_e48_checked p29_e48_private rfl rfl rfl
        333107014216 (by decide +kernel)) h

end Erdos151.Order67.Master
