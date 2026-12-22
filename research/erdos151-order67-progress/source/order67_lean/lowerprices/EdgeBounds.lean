import order67_lean.lowerprices.Columns
import order67_lean.lowerprices.Domain
import order67_lean.lowerprices.UnitsCover

/-! The two orientations of an edge contribute the two terms of its
unordered column, including equal endpoint keys. The even degree sum gives
the family mass bound of 435. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41
open scoped Classical

private theorem sum_ends {Q : Host} (f : V → V → Int) (n : Nat)
    (cap : ∀ v, degree Q v ≤ 13) (ok : ∀ v y, Q.adj v y → f v y + f y v ≤ n) :
    Exterior41.total (fun v => Exterior41.total (fun y => keep (Q.adj v y) (f v y))) ≤
      435 * (n : Int) := by
  have mass : edges Q ≤ 435 := by
    have le : twice Q ≤ Exterior41.total (fun _ => 13) := by
      rw [← sum_degree]
      exact Exterior41.total_le fun v => by have := cap v; omega
    have all : Exterior41.total (fun _ => 13) = 67 * 13 := by
      simpa [keep,count_all] using total_keep (fun _ => True) 13
    rw [all,twice_edges] at le
    omega
  let h := fun v y => keep (Q.adj v y) (f v y)
  have bound : Exterior41.total (fun v => Exterior41.total (h v)) +
      Exterior41.total (fun y => Exterior41.total (fun v => h v y)) ≤
      twice Q * (n : Int) := by
    rw [← total_add,← sum_degree,Int.mul_comm,← total_mul]
    apply Exterior41.total_le
    intro v
    rw [← total_add,Int.mul_comm,degree,← total_keep]
    apply Exterior41.total_le
    intro y
    by_cases e : Q.adj v y
    · simpa [h,keep,e,Q.symm e] using ok v y e
    · have r : ¬ Q.adj y v := fun t => e (Q.symm t)
      simp [h,keep,e,r]
  rw [← transpose h,twice_edges,Int.mul_assoc] at bound
  have pay := Int.mul_le_mul_of_nonneg_right mass (Int.natCast_nonneg n)
  change Exterior41.total (fun v => Exterior41.total (h v)) ≤ _
  omega

variable {G : Host} {k : V → Nat} {c : Book}

theorem bare_bound (h4 : K4Free G) (cap : Cap G) (a : LocalProfile G k) (b : Checked c) :
    Exterior41.total (fun v => Exterior41.total
      (fun y => keep (Bare G v y) (bareEnd c (key G v) (key G y)))) ≤ 435 * (c.f.bare : Int) := by
  let Q : Host := {
    adj := Bare G
    symm := fun e => ⟨G.symm e.1,fun ⟨z,i,j⟩ => e.2 ⟨z,j,i⟩⟩
    loopless := fun v e => G.loopless v e.1 }
  refine sum_ends (Q := Q) (fun v y => bareEnd c (key G v) (key G y)) c.f.bare ?_ ?_
  · intro v
    exact Nat.le_trans (degree_mono (G := Q) (H := G) (fun _ _ e => e.1) v)
      (degree_le h4 cap v)
  · intro v y e
    have t := b.pair _ (listed h4 cap a v).1 _ (listed h4 cap a y).1
    simp only [pairTest,bare_compatible (G := G) (x := v) (y := y) e,Bool.not_true,
      Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.1

theorem mark_bound (h4 : K4Free G) (cap : Cap G) (a : LocalProfile G k) (b : Checked c) :
    Exterior41.total (fun v => Exterior41.total
      (fun y => keep ((marked G).adj v y) (markEnd c (key G v) (key G y)))) ≤
        435 * (c.f.mark : Int) := by
  refine sum_ends (Q := marked G) (fun v y => markEnd c (key G v) (key G y)) c.f.mark ?_ ?_
  · intro v
    exact Nat.le_trans (degree_mono (marked_sub G) v) (degree_le h4 cap v)
  · intro v y e
    have t := b.pair _ (listed h4 cap a v).1 _ (listed h4 cap a y).1
    simp only [pairTest,marked_mixed e,marked_mixed ((marked G).symm e),Bool.false_or,
      Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.2.1

private theorem contacts_le_raw (d b t : Nat) (bd : b ≤ 13) :
    contacts d b ≤ rawFloor d b t := by
  unfold rawFloor
  split
  next a =>
    rw [a.1]
    have all : (List.range 14).all (fun j => decide (contacts 13 j ≤ 192)) = true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all b (List.mem_range.mpr (by omega)))
  split
  · exact Nat.le_refl _
  next a =>
    rw [show d = b by omega]
    split
    · split <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Nat.le_refl _

theorem Links.raw_upper (h4 : K4Free G) (cap : Cap G) (L : Links G k) (v : V) :
    Pay.rawSupply G (fun x => Exterior41.total (L.u x)) v ≤
      8 * (bareDegree G v : Int) + 16 * highBare G v + 22 * degree (marked G) v := by
  unfold Pay.rawSupply Pay.rawBare highBare
  change _ ≤ 8 * (count (Bare G v) : Int) + _ + 22 * (count ((marked G).adj v) : Int)
  simp only [← indicator,← total_mul,← total_add]
  apply Exterior41.total_le
  intro y
  have d := degree_le h4 cap y
  have part := degree_split G y
  by_cases m : (marked G).adj v y
  · have f := (marked G).symm m
    obtain ⟨z,zv,zy⟩ := m.2
    have a := L.extendsLink y v z f.1 (G.symm zy) (G.symm zv)
    have pos : 0 < degree (L.F y) v := WitnessCore.support_iff_degree_pos.mp ⟨z,a⟩
    have lt := L.degree_lt f
    have nb : ¬ Bare G v y := fun b => b.2 m.2
    simp only [keep,Links.u,Links.units,m,f,m.1,nb,false_and,if_false,if_true]
    omega
  rw [L.off m]
  by_cases e : G.adj v y
  · have b : Bare G v y := ⟨e,fun r => m ⟨e,r⟩⟩
    by_cases hi : 6 ≤ bareDegree G y <;> simp [keep,m,b,e,hi] <;> omega
  · have b : ¬ Bare G v y := fun r => e r.1
    simp [keep,m,b,e]

/-- The raw admissibility test is a consequence of the same contact floors
used to fund the supply inequalities. -/
theorem profile_of_contacts (h4 : K4Free G) (cap : Cap G) (L : Links G k)
    (floor : Pay.Floors G (fun x => Exterior41.total (L.u x)))
    (retention : ∀ x, Retains G x (k x))
    (eleven : ∀ x, 11 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 6)
    (twelve : ∀ x, 12 ≤ bareDegree G x + k x → bareDegree G x - highBare G x ≤ 5)
    (five : ∀ x, active G x → bareDegree G x = 5 → 3 ≤ highBare G x) :
    LocalProfile G k := by
  refine ⟨retention,fun x => L.linkOK_of_retains (retention x),eleven,twelve,?_,five⟩
  intro v
  have upper := L.raw_upper h4 cap v
  have low := (Pay.cover h4 cap L.cover floor v).1
  have nonneg := (Pay.incoming_bounds h4 cap v).1
  have part := degree_split G v
  have capv := degree_le h4 cap v
  have high := highBare_le G v
  have comp := contacts_le_raw (degree G v) (bareDegree G v) (Pay.highBare G v) (by omega)
  unfold Pay.rawResidual at low
  omega

end Erdos151.Order67.LowerPrices
