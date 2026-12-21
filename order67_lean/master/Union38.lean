import order67_lean.master.Band33

/-! Validate either an excess ceiling or a debt ceiling with the same
prices. The two pieces correspond to D - E below eight and at least eight. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

open private Force32Walk.grid_debt from order67_lean.master.Force32Walk

/- Use monotonicity in debt to check each interval only at its ends. -/
private def splits (clean : Bool) (e : Int) : List Int :=
  if clean then
    if e = 52 then [58] else if e = 54 then [55] else []
  else
    match e.toNat with
    | 22 => [62,89]
    | 24 => [80]
    | 26 => [64]
    | 28 => [76]
    | 40 => [67]
    | 42 => [83]
    | 44 => [88]
    | 46 | 56 => [107]
    | 48 => [119]
    | 52 => [62]
    | 54 => [66,134]
    | _ => []

private def prices (c : Book) (a : AcrossRates) (m e lo hi : Int) : Bool :=
  decide (hi ≤ 190 ∧ scale * (3 * loss32 e hi) - (m + c.e*e + c.debt*lo) +
    c.one - a.xa*e ≤ c.f.cut)

private def debtRows38 (c : Book) (a : AcrossRates) (m e lo hi : Int) : List Int → Bool
  | [] => decide (hi < lo) || prices c a m e lo hi
  | v::vs => prices c a m e lo v && debtRows38 c a m e (v+1) hi vs

private theorem rows_sound {c : Book} {a : AcrossRates} {m e lo hi d : Int}
    (pos : 0 ≤ c.debt) (emin : 22 ≤ e) (emax : e ≤ 86) (even : e % 2 = 0)
    (low : lo ≤ d) (high : d ≤ hi) (dd : 0 ≤ d) {l : List Int}
    (check : debtRows38 c a m e lo hi l = true) :
    scale * (3 * loss32 e d) - (m + c.e*e + c.debt*d) + c.one - a.xa*e ≤ c.f.cut := by
  have endpoint (s t : Int) (ok : prices c a m e s t = true) (l : s ≤ d) (h : d ≤ t) :
      scale * (3 * loss32 e d) - (m + c.e*e + c.debt*d) + c.one - a.xa*e ≤ c.f.cut := by
    simp only [prices,decide_eq_true_eq] at ok
    have := Force32Walk.grid_debt (by omega : 18 ≤ e) (by omega) even dd h ok.1
    have := Int.mul_le_mul_of_nonneg_left l pos
    unfold scale at *
    omega
  induction l generalizing lo with
  | nil =>
    simp only [debtRows38,Bool.or_eq_true,decide_eq_true_eq] at check
    exact endpoint lo hi (check.resolve_left (by omega)) low high
  | cons v vs ih =>
    simp only [debtRows38,Bool.and_eq_true] at check
    by_cases h : d ≤ v
    · exact endpoint lo v check.1 low h
    exact ih (by omega : v+1 ≤ d) check.2

def union38 (c : Book) (a : AcrossRates) (m e0 d0 : Int) (clean : Bool) : Bool :=
  decide (0 ≤ c.debt) &&
  ((List.range (40-c.H)).all fun i =>
    let t : Int := 28+i
    decide (m ≤ c.live*t + 4 * (a.ai2 : Int) * t * (67 - (c.H : Int) - t))) &&
  (List.range 33).all fun i =>
    let e := 22 + 2*(i : Int)
    let base := if clean then e else e + 8
    let low := if e0 ≤ e then base else max base d0
    let top := if clean then e + 7 else 145
    debtRows38 c a m e low top (splits clean e)

theorem union38_sound {c : Book} {a : AcrossRates} {m e0 d0 : Int} {clean : Bool}
    (check : union38 c a m e0 d0 clean = true) (floor : 28 ≤ supportSize G)
    (size : supportSize G + c.H ≤ 67)
    (lo : 22 ≤ exc (J G)) (hi : exc (J G) ≤ 86)
    (even : exc (J G) % 2 = 0)
    (bottom : exc (J G) ≤ debt G) (upper : debt G ≤ 145)
    (mode : clean = true ↔ debt G ≤ exc (J G) + 7)
    (more : e0 ≤ exc (J G) ∨ d0 ≤ debt G) :
    scale * (3 * loss32 (exc (J G)) (debt G)) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut := by
  simp only [union38,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  obtain ⟨⟨pos,ord⟩,test⟩ := check
  have ord := ord (supportSize G - 28) (by omega)
  rw [show 28 + ((supportSize G - 28 : Nat) : Int) = supportSize G by omega] at ord
  have test := test ((exc (J G) - 22) / 2).toNat (by omega)
  rw [show 22 + 2 * (((exc (J G) - 22) / 2).toNat : Int) = exc (J G) by omega] at test
  let base := if clean then exc (J G) else exc (J G) + 8
  let low := if e0 ≤ exc (J G) then base else max base d0
  let top := if clean then exc (J G) + 7 else 145
  have bounds : low ≤ debt G ∧ debt G ≤ top := by
    unfold low top base
    cases clean <;> simp at mode ⊢ <;> split <;> omega
  have cut := rows_sound pos lo hi even bounds.1 bounds.2 (by omega) test
  unfold livePrice acrossCost
  omega

end Erdos151.Order67.Master
