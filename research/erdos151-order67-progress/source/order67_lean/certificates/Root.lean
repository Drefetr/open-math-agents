import order67_lean.certificates.Mixed

/-! One upstream coefficient of the mixed minimum. The T11 bounds and the
graph neighbourhood inequality remain inputs. Only the published slope 41 is needed. -/
namespace Erdos151.Order67.Certificates.H38.Root

/-- Pairs (degree d, T11[52-d]) in the N=53 comparison. -/
def table : List (Int × Int) :=
  [(0,229), (1,216), (2,203), (3,191), (4,180), (5,170), (6,159),
   (7,149), (8,139), (9,128), (10,119), (11,109), (12,100)]

def f (t : Int × Int) : Int := 2*(t.1*t.1 + t.2) - 53*t.1

def floorAt (r low : Int) : Bool :=
  table.all fun t => decide (low ≤ 1000*f t + r*t.1)

private theorem sum_floor {r low : Int} (ok : floorAt r low = true)
    (xs : List (Int × Int)) (hits : ∀ t ∈ xs, t ∈ table) :
    low * (xs.length : Int) ≤ 1000 * sumBy f xs + r * sumBy Prod.fst xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons t ts ih =>
    have one : low ≤ 1000*f t + r*t.1 :=
      of_decide_eq_true (List.all_eq_true.mp ok t (hits t (List.mem_cons_self ..)))
    have rest := ih (fun u hu => hits u (List.mem_cons_of_mem _ hu))
    rw [List.length_cons, Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one,
        sumBy, sumBy, Int.mul_add, Int.mul_add]
    omega

def fee : Int := (26*367200 + 27*310000) / (2*41)

/-- v=41, β=100. C uses (1000+2β)v and its complement uses 1000v. -/
theorem comparison (cs ys : List (Int × Int)) (edges : Int)
    (hc : cs.length = 26) (hy : ys.length = 27)
    (labels : ∀ t ∈ cs ++ ys, t ∈ table)
    (degrees : sumBy Prod.fst cs + sumBy Prod.fst ys = 2*edges)
    (neighbourhood : sumBy f cs + sumBy f ys ≤ 0) :
    fee ≤ 1000*edges + 100*sumBy Prod.fst cs := by
  have ac := sum_floor (r := 49200) (low := 367200) (by decide +kernel)
    cs (fun t h => labels t (List.mem_append.mpr (.inl h)))
  have ay := sum_floor (r := 41000) (low := 310000) (by decide +kernel)
    ys (fun t h => labels t (List.mem_append.mpr (.inr h)))
  rw [hc] at ac
  rw [hy] at ay
  have whole : 26*367200 + 27*310000 ≤ (2*41)*(1000*edges + 100*sumBy Prod.fst cs) := by
    omega
  rw [show fee = 218502 by decide]
  omega

/-- The Y(13,4) root has p > m, so its direct charge is 4 times the fee. -/
theorem coefficient :
    fee = 218502 ∧ (26*367200 + 27*310000 : Int) % (2*41) = 36 ∧
    1000*mixed22.u + 200*mixed22.v - 4*fee = 605992 ∧
    Sparse.bill (Sparse.unit 557) 13 mixed22.witness = 605992 ∧
    mixed22.w 557 = -7329918824398 := by decide +kernel

end Erdos151.Order67.Certificates.H38.Root
