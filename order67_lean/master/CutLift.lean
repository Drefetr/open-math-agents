import order67_lean.master.CutCharge

/-! Two objectives on the same host. The initial price charges back the
entire fee. The second price keeps the actual deletion payment. -/
namespace Erdos151.Order67.Master.CutPrice
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
noncomputable section
local notation "sumV" => Exterior41.total
variable {G : Host} {c : Book} {p : Plan} {a : AcrossRates} {r : V → Nat}

def credit (p : Plan) (G : Host) : Int :=
  if p.start then sumV (fun v => fee28 (Reduction.bareDegree G v)) else 0

theorem total_rebate (p : Plan) (G : Host) :
    sumV (fun v => rebate p (key G v)) = scale * (3 * credit p G) := by
  unfold rebate credit
  split
  · simp only [total_mul]
    rfl
  · simp

theorem lift (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (sz : supportSize G ≤ 33) (e : exc (J G) ≤ 30)
    (H : Reduction.highCount G = c.H) (L : Links G r) (h : Inputs L)
    (b : Passed c a p) (ok : PrivOK c) (top : Selection.width G ≤ p.top) {loss : Int}
    (cost : acrossCost a c.H (supportSize G) (exc (J G)) ≤ sumV (fun v =>
      sevenBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v)))
    (cut : scale * (3 * loss) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut) :
    scale * (wScore G r (loss + credit p G) - 87 * 1336) ≤ weightedUpper c := by
  let bonus := fun v =>
    sevenBill c a (key G v) (degree G v) (r v) (Selection.r G v) (Selection.a G v) +
    adj p (key G v) (degree G v) (Selection.r G v) + rebate p (key G v)
  have profile := profile_of_contacts f.free f.cap L h.floors h.retention h.eleven h.twelve h.five
  refine weighted_lift (c := c) (n := 10^16) (m := 10^16) (l := c.f.mark)
    (gain := acrossCost a c.H (supportSize G) (exc (J G)) + scale * (3 * credit p G))
    f.free f.cap H L h b.checks bonus ?_ ?_ ok ?_
  · intro v
    obtain ⟨group,variant⟩ := listed f.free f.cap profile v
    obtain ⟨hr,ha,h8⟩ := across_domain f.free f.cap v
    exact b.vertex _ group _ variant (legal_occurs f.free stop profile v) _ _ hr ha h8
  · have x := bare_bound f l tables stop sz e L profile b top
    have y : sumV (atMark c G) ≤ 435 * (c.f.mark : Int) :=
      mark_bound (c := allowance c) f.free f.cap profile b.checks
    unfold bonus
    rw [total_add,total_add,total_rebate]
    omega
  · rw [Int.mul_add,Int.mul_add]
    omega

theorem exact_width (f : Facts G) (stop : NoSigning G) (L : Links G r) (h : Inputs L) :
    width3 G r = 3 * Selection.width G := by
  have profile := profile_of_contacts f.free f.cap L h.floors h.retention h.eleven h.twelve h.five
  unfold width3 Selection.width
  rw [← total_mul]
  apply total_congr
  intro v
  have legal : degree G v = Reduction.bareDegree G v ∨
      (Reduction.bareDegree G v + 5 ≤ degree G v ∧
       r v + 2 ≤ degree G v - Reduction.bareDegree G v) :=
    legal_occurs f.free stop profile v
  unfold LowerPrices.width
  dsimp only
  split <;> split <;> omega

def zeroBand (c : Book) (a : AcrossRates) (m start : Int) (num : Nat) (q r : Int) (b : Nat := 28) : Bool :=
  ((List.range (68-b-c.H)).all fun i =>
    let t : Int := b+i
    decide (m ≤ c.live*t + 4 * (a.ai2 : Int) * t * (67 - (c.H : Int) - t))) &&
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (min r (185-e)-q+1).toNat).all fun j =>
      let d := e + q + (j : Int)
      decide (scale * (3 * (0 : Int)) - (m + c.e*e + c.debt*d) + c.one - a.xa*e ≤ c.f.cut)

theorem zeroBand_sound {G : Host} {c : Book} {a : AcrossRates} {m start : Int} {num : Nat} {q r : Int} {b : Nat}
    (check : zeroBand c a m start num q r b = true) (floor : b ≤ supportSize G)
    (size : supportSize G + c.H ≤ 67)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2 * (num : Int))
    (even : (exc (J G) - start) % 2 = 0)
    (bottom : exc (J G) + q ≤ debt G) (top : debt G ≤ exc (J G) + r) (total : debt G ≤ 185) :
    scale * (3 * (0 : Int)) - livePrice c G + c.one -
      acrossCost a c.H (supportSize G) (exc (J G)) ≤ c.f.cut := by
  simp only [zeroBand,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have ord := check.1 (supportSize G - b) (by omega)
  rw [show (b : Int) + ((supportSize G - b : Nat) : Int) = supportSize G by omega] at ord
  have test := check.2 ((exc (J G) - start) / 2).toNat (by omega)
  rw [show start + 2 * (((exc (J G) - start) / 2).toNat : Int) = exc (J G) by omega] at test
  have cut := test (debt G - exc (J G) - q).toNat (by omega)
  rw [show exc (J G) + q + ((debt G - exc (J G) - q).toNat : Int) = debt G by omega] at cut
  unfold livePrice acrossCost
  omega

end
end Erdos151.Order67.Master.CutPrice
