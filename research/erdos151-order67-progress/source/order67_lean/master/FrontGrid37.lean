import order67_lean.master.SevenFrontRows37
import order67_lean.master.PeelTuran37
import order67_lean.master.Paid37
import order67_lean.master.SevenWidth37

/-! If seven or more vertices are exposed, the Turán bound for
seven, eight and nine vertices forces at least 15, 14 and 13 crossing
marks respectively. At ten or more, the unit price alone suffices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

private def needed (q : Int) : Int :=
  if 15 ≤ q then 7 else if 14 ≤ q then 8 else if 13 ≤ q then 9 else 10

private theorem needed_le (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 37) (sz : 28 ≤ supportSize G)
    (big : 7 ≤ count (exposed G)) :
    needed (debt G - exc (J G)) ≤ (count (exposed G) : Int) := by
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have bound := (exposedTuran37 f.free f.cap stop done eq).1
  unfold needed
  by_cases c : count (exposed G) = 7
  · rw [c] at bound
    split_ifs <;> omega
  by_cases d : count (exposed G) = 8
  · rw [d] at bound
    split_ifs <;> omega
  by_cases e : count (exposed G) = 9
  · rw [e] at bound
    split_ifs <;> omega
  split_ifs <;> omega

private def threshold (t d e : Int) : Int :=
  min (needed (d-e)) (max 0 ((55 - d - 3*(t-28))/2))

def frontGrid37 (c : Book) (a : AcrossRates) (s : FrontRates) : Bool :=
  decide (c.H = 37 ∧ a.lim = 2 ∧ a.hi = 0 ∧ s.ext = 0 ∧ 0 ≤ s.unit ∧ a.top = 28) &&
  (List.range 4).all fun i =>
    let e := 22 + 2*(i : Int)
    (List.range (50-e).toNat).all fun j =>
      let d := e + 8 + (j : Int)
      (List.range 3).all fun k =>
        let t := 28 + k
        decide (63 * (widthFloor37 a.top - 1) < 83358 + 3 * (422 + 8 * d - loss32 e d) ∧
          scale * (3 * loss32 e d) - (c.live * t + c.e * e + c.debt * d) + c.one -
            (acrossCost a c.H t e + s.unit * threshold t d e) ≤ c.f.cut)

theorem front_price37 {c : Book} {a : AcrossRates} {s : FrontRates}
    (f : Facts G) (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 37)
    (fl : WitnessCore.OrderFloor G 28) (tables : ShortTables) (l : Lower)
    (ex : ∀ Q, Witness G Q → 22 ≤ exc Q)
    (lo : 22 ≤ exc (J G)) (hi : exc (J G) ≤ 28) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G) (b : SevenFront37Checked c a s)
    (ok : PrivOK c) (neg : weightedUpper c < 0) (check : frontGrid37 c a s = true) :
    count (exposed G) ≤ 6 ∧
    debt G + 2 * (count (exposed G) : Int) + 3*((supportSize G : Int)-28) ≤ 53 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have := f.top
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have even := f.even
  simp only [frontGrid37,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at check
  obtain ⟨⟨H,lim,zero,noE,positive,top⟩,check⟩ := check
  have room : 67 ≤ a.lim + c.H + supportSize G := by omega
  have q := check ((exc (J G)-22)/2).toNat (by omega)
  rw [show 22+2*(((exc (J G)-22)/2).toNat : Int) = exc (J G) by omega] at q
  have v := q (debt G-exc (J G)-8).toNat (by omega)
  rw [show exc (J G)+8+((debt G-exc (J G)-8).toNat : Int) = debt G by omega] at v
  have x := v (supportSize G-28) (by omega)
  rw [show 28+(supportSize G-28) = supportSize G by omega] at x
  obtain ⟨lower,cert⟩ := x
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
    (by omega) l.nine l.ten ret
  have width : widthFloor37 a.top ≤ Selection.width G := by
    have := Across.width37_paid f.free f.cap stop eq paid
    omega
  have cost := Across.zero_bound (c := c) (r := r) f.free f.cap (eq.trans H.symm) a room zero
  have pure := sum_pureWidth37 f.free f.cap tables fl f.individual
    (n := 30-a.lim) (.inr ⟨by omega,by omega,hi,ex⟩) (by omega) L
    (Selection32.validReduced12 l.nine l.ten) (eq.trans H.symm) a (by omega) db width
  refine exclude (width37_price f.free f.cap stop done (eq.trans H.symm) noE room L h
    (width37_of_fixed b) ok cost pure ?_) neg paid
  have enough : threshold (supportSize G) (debt G) (exc (J G)) ≤ (count (exposed G) : Int) := by
    unfold threshold
    by_cases big : 7 ≤ count (exposed G)
    · exact Int.le_trans (min_le_left ..) (needed_le f stop done eq size big)
    refine Int.le_trans (min_le_right ..) ?_
    omega
  have high := Int.mul_le_mul_of_nonneg_left enough positive
  unfold livePrice
  rw [Int.natCast_zero,Int.zero_mul]
  omega

end Erdos151.Order67.Master
