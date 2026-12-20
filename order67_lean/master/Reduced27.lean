import order67_lean.master.ReducedFull
import order67_lean.master.ReducedSlice
import order67_lean.master.Budget

/-! Population monotonicity for the common full price, followed by the
27-high price with its allowance checked at every attainable walk length. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 ComparisonFloors LiveDeletion

private theorem smallerHigh (c : Book) (p : Key) (d k : Nat)
    (empty : (c.rates p).priv = []) {n : Nat} (le : n ≤ c.H) :
    vertexBill { c with H := n } p d k ≤ vertexBill c p d k := by
  rcases Nat.eq_or_lt_of_le le with e|lt
  · rw [e]; exact Int.le_refl _
  have clip : baseClip n p d ≤ baseClip c.H p d := by
    unfold baseClip
    have bound : clipFloor c.H d p.b p.t ≤ clipFloor n d p.b p.t + 2 := by
      unfold clipFloor
      split
      · omega
      repeat' split
      all_goals omega
    omega
  have back : baseBack c.H p d ≤ baseBack n p d := by unfold baseBack; omega
  have := Int.mul_le_mul_of_nonneg_left clip (Int.natCast_nonneg (c.rates p).clip)
  have := Int.mul_le_mul_of_nonneg_left back (Int.natCast_nonneg (c.rates p).back)
  simp only [vertexBill,ps,empty,List.map_nil,base,points]
  cases p.high <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem restricted_mono {c : Book} (b : Restricted c) {n : Nat} (le : n ≤ c.H) :
    Restricted { c with H := n } := by
  have old (p : Key) (hp : p ∈ groups) := b.localRows p hp
  simp only [restrictedTest,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,
    decide_eq_true_eq] at old
  refine ⟨⟨?_,b.checks.pair⟩,?_⟩
  · intro p hp
    have a := b.checks.single p hp
    simp only [localTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a ⊢
    refine ⟨⟨⟨?_,a.1.1.2⟩,a.1.2⟩,a.2⟩
    intro dk hd
    exact Int.le_trans (smallerHigh c p dk.1 dk.2 (old p hp).1 le) (a.1.1.1 dk hd)
  intro p hp
  simp only [restrictedTest,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,
    decide_eq_true_eq]
  exact ⟨(old p hp).1,fun dk hd ok =>
    Int.le_trans (smallerHigh c p dk.1 dk.2 (old p hp).1 le) ((old p hp).2 dk hd ok)⟩

theorem reduced_full {G : Host} {r : V → Nat} (k : K4Free G) (cap : Cap G)
    (hi : highCount G ≤ 31) (L : Links G r) (h : ReducedInputs L) : full G ≤ 88 := by
  let c := {simpleFullBook with H := highCount G}
  have b : Restricted c := restricted_mono simpleFullChecked hi
  have eq : value c G r = full G := by
    apply total_congr
    intro v
    have mk : degree G v - bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    have mode : c.slice = false := rfl
    by_cases a : active G v <;> simp [points,mode,key,mk,keep,a]
  have u := reduced_bound k cap rfl L h b
  rw [eq] at u
  change 100000000 * full G +
    ((-131405922) * (highCount G : Int) + (-131405922) * (67 - (highCount G : Int)) + 0 - 0) +
    (0 * (supportSize G : Int) + 0 * Lower33.exc (J G) + 0 * debt G) ≤
      simpleFullBook.f.correction - 0 at u
  rw [show simpleFullBook.f.correction = 18681 by decide +kernel] at u
  omega

set_option maxHeartbeats 16000000 in
theorem allowance27 {n : Nat} {g : Int} (nj : n ≤ 8) (lo : 0 ≤ g) (hi : g ≤ 215) :
    3900000000 * (1336 - 4 * (val strong13 (67-(n+1)) : Int)
      - 36 * ((n : Int)+1) + 2 * allowance n g) + 235034457684 ≤
    4138765956 * (27+(n : Int)) + 5796939954 * (18+8*(n : Int)) +
    4085714295 * (18+8*(n : Int)+g) + 741 := by
  have scan : (List.range 9).all (fun i => (List.range 216).all fun x =>
      decide (3900000000 * (1336 - 4 * (val strong13 (67-(i+1)) : Int)
        - 36 * ((i : Int)+1) + 2 * allowance i x) + 235034457684 ≤
        4138765956 * (27+(i : Int)) + 5796939954 * (18+8*(i : Int)) +
        4085714295 * (18+8*(i : Int)+x) + 741)) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan n
    (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

theorem exclude_reduced27 {G : Host} {r : V → Nat} (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 27)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (L : Links G r) (h : ReducedInputs L)
    (terminal : ∀ j P p a, Walk G j P p a → Colourable (inherited G P) → j ≤ 9 →
      3 * (4 * (val strong13 (67-j) : Int) + p) ≤ width3 G r) : False := by
  have fullHi := reduced_full k cap (by omega) L h
  have top : exc (J G) ≤ 88 := by
    have := crossing_identity k
    have := crossing_nonneg G
    omega
  have := support_bound k cap
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  obtain ⟨n,S,u,v,b,w,c,t,base,energyHi,lim,paid⟩ :=
    paid_suffix k cap (by omega) fl ex .root start
  rw [energy,WitnessCore.live_all] at energyHi
  change b ≤ exc (J G) at energyHi
  rw [WitnessCore.live_all] at t
  change 27+n ≤ supportSize G at t
  rw [debt_root] at lim paid
  have := debt_upper G
  have cert := allowance27 (n := n) (g := debt G - b) (by omega) (by omega) (by omega)
  rw [Nat.zero_add] at w
  have term := terminal _ _ _ _ w c (by omega)
  have bill := reduced_bound k cap eq L h slice27Checked
  have vEq : LowerPrices.value slice27Book G r = 13 * width3 G r := by
    unfold LowerPrices.value width3
    have s : slice27Book.slice = true := rfl
    have q : slice27Book.weighted = false := rfl
    simp [points,s,q,key,total_mul]
  rw [vEq] at bill
  change 100000000 * (13 * width3 G r) +
    ((-46190756118) * 27 + (-104325757575) * (67 - 27) + 235034457684 - 235034457684) +
    (4138765956 * (supportSize G : Int) + 5796939954 * exc (J G) +
      4085714295 * debt G) ≤ slice27Book.f.correction - 0 at bill
  rw [show slice27Book.f.correction = 7729878 by decide +kernel] at bill
  omega

end Erdos151.Order67.Master
