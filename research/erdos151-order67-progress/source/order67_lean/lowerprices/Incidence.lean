import order67_lean.lowerprices.Columns
import order67_lean.lowerprices.Domain
import order67_lean.lowerprices.Payments
import order67_lean.lowerprices.UnitsCover

/-! The raw and clipped balances use the same incoming sum and the same
high labels as the two orientations of the sparse edge columns. -/
namespace Erdos151.Order67.LowerPrices.Pay
open Reduction Exterior41
open scoped Classical

private theorem kh (G : Host) (x : V) : (key G x).high = true ↔ high G x :=
  key_high G x
private theorem kb (G : Host) (x : V) : (key G x).b = bareDegree G x := rfl
private theorem kt (G : Host) (x : V) : (key G x).t = highBare G x := rfl

theorem raw_eq (G : Host) (M : V → Int) (v : V) :
    rawResidual G M v =
      -(rawFloor (degree G v) (bareDegree G v) (highBare G v) : Int) +
      Exterior41.total (fun y => keep (Bare G v y) (rawB (key G y))) +
      Exterior41.total (fun y => keep ((marked G).adj v y) (rawM (key G y))) + M v := by
  have eq : 2 * rawBare G v =
      Exterior41.total (fun y => keep (Bare G v y) (rawB (key G y))) +
      Exterior41.total (fun y => keep ((marked G).adj v y) (rawM (key G y))) := by
    unfold rawBare
    rw [← total_mul,← total_add]
    apply total_congr
    intro y
    by_cases e : G.adj v y <;> by_cases c : Common G v y <;>
      simp [keep,Bare,marked,e,c,rawB,rawM,key] <;> omega
  unfold rawResidual rawSupply
  omega

theorem clip_eq (G : Host) (M : V → Int) (v : V) :
    clipResidual G M v =
      baseClip (highCount G) (key G v) (degree G v) +
      Exterior41.total (fun y => keep (Bare G v y) (clipB (key G v) (key G y))) +
      Exterior41.total (fun y => keep ((marked G).adj v y) (clipM (key G y))) + M v := by
  have eq : 2 * clipBare G v - 4 * highMarked G v =
      Exterior41.total (fun y => keep (Bare G v y) (clipB (key G v) (key G y))) +
      Exterior41.total (fun y => keep ((marked G).adj v y) (clipM (key G y))) := by
    unfold clipBare highMarked
    rw [← indicator,← total_mul,← total_mul,← total_sub,← total_add]
    apply total_congr
    intro y
    by_cases e : G.adj v y <;> by_cases c : Common G v y <;>
      by_cases h : high G v <;> by_cases l : high G y <;>
      simp [keep,Bare,marked,e,c,clipB,clipM,kh,kb,kt,h,l] <;> omega
  have b : baseClip (highCount G) (key G v) (degree G v) =
      4 * ((highCount G : Int) - highBare G v - keep (high G v) 1) -
      clipFloor (highCount G) (degree G v) (bareDegree G v) (highBare G v) := by
    by_cases h : high G v <;> simp [baseClip,kh,kb,kt,keep,h]
  rw [b]
  unfold clipResidual clipSupply
  omega

theorem back_eq (G : Host) (v : V) :
    backCredit G v = Exterior41.total (fun y => keep (Bare G v y) (backB (key G y))) := by
  unfold backCredit
  apply total_congr
  intro y
  have eq : bareDegree G y = degree G y ↔ degree G y = bareDegree G y := eq_comm
  simp [dmax,backB,key,highBare,LowerPrices.highBare,high,eq]

theorem back_mark_eq (G : Host) (v : V) :
    4 * (highMarked G v : Int) =
      Exterior41.total (fun y => keep ((marked G).adj v y) (backM (key G y))) := by
  unfold highMarked
  rw [← indicator,← total_mul]
  apply total_congr
  intro y
  by_cases h : high G y <;> by_cases e : (marked G).adj v y <;>
    simp [keep,h,e,backM,kh]

theorem back_bound {G : Host} (k : K4Free G) (cap : Cap G) {v : V} (h : high G v) :
    baseBack (highCount G) (key G v) (degree G v) +
      Exterior41.total (fun y => keep ((marked G).adj v y) (backM (key G y))) ≤
    slack G v + 2 * Exterior41.total (fun y => keep (Bare G v y) (backB (key G y))) := by
  rw [← back_eq,← back_mark_eq,baseBack,kt]
  have := back k cap h
  omega

theorem demand_eq (G : Host) (v : V) :
    demand (key G v) (degree G v) = need G v := by
  have lo : (key G v).high = false ↔ ¬ high G v := by rw [Bool.eq_false_iff,Ne,kh]
  simp [demand,need,keep,lo]

private theorem floor_contacts {d b : Nat} (bd : b ≤ d) (t : Nat) :
    contacts d b ≤ rawFloor d b t := by
  unfold rawFloor
  split
  next e =>
    obtain ⟨rfl,h⟩ := e
    have : b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  split
  · exact Nat.le_refl _
  next e =>
    have eq : d = b := by omega
    subst d
    split
    · split <;> decide
    · decide
    · decide
    · exact Nat.le_refl _

variable {G : Host} {k : V → Nat}

private theorem per_mark (h4 : K4Free G) (cap : Cap G) (L : Links G k)
    {v y : V} (e : (marked G).adj v y) : rawM (key G y) + L.u v y ≤ 22 := by
  obtain ⟨z,zv,zy⟩ := e.2
  have m : 0 < degree (L.F y) v :=
    WitnessCore.support_iff_degree_pos.mp
      ⟨z,L.extendsLink y v z (G.symm e.1) (G.symm zy) (G.symm zv)⟩
  have := L.degree_lt ((marked G).symm e)
  have := degree_split G y
  have := degree_le h4 cap y
  simp only [rawM,kb,Links.u,Links.units,(marked G).symm e,if_true]
  omega

/-- The raw catalogue filter costs no additional host hypothesis. -/
theorem profile_raw (h4 : K4Free G) (cap : Cap G) (L : Links G k)
    (f : Floors G (fun x => Exterior41.total (L.u x))) (v : V) :
    contacts (degree G v) (bareDegree G v) ≤ 2 * (4 * (bareDegree G v - highBare G v) +
      12 * highBare G v + 11 * degree (marked G) v) := by
  have bound :
      Exterior41.total (fun y => keep (Bare G v y) (rawB (key G y))) +
      Exterior41.total (fun y => keep ((marked G).adj v y) (rawM (key G y))) +
      Exterior41.total (L.u v) ≤
        8 * (bareDegree G v : Int) + 16 * highBare G v + 22 * degree (marked G) v := by
    unfold bareDegree highBare degree
    rw [← indicator,← indicator,← indicator,← total_mul,← total_mul,← total_mul,
      ← total_add,← total_add,← total_add,← total_add]
    apply total_le
    intro y
    have b : keep (Bare G v y) (rawB (key G y)) ≤
        8 * keep (Bare G v y) 1 + 16 * keep (Bare G v y ∧ high G y) 1 := by
      have := degree_split G y
      have := degree_le h4 cap y
      by_cases e : Bare G v y <;> by_cases h : 6 ≤ bareDegree G y <;>
        simp [keep,rawB,kb,e,high,h] <;> omega
    by_cases e : (marked G).adj v y
    · have := per_mark h4 cap L e
      simp only [keep,e,if_true] at b ⊢
      omega
    · rw [L.off e]
      simpa [keep,e] using b
  have r := (cover h4 cap L.cover f v).1
  rw [raw_eq] at r
  have c := floor_contacts (Nat.le.intro (by rw [Nat.add_comm,degree_split G v] :
    bareDegree G v + degree (marked G) v = degree G v)) (highBare G v)
  have a : highBare G v ≤ bareDegree G v := highBare_le G v
  have i := (incoming_bounds h4 cap v).1
  omega

end Erdos151.Order67.LowerPrices.Pay
