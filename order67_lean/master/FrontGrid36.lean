import order67_lean.master.FrontSize36

/-! Isolate the scalar part of each price. The link with the full
price vectors is by definitional equality. -/
namespace Erdos151.Order67.Master.Front36
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

structure CutData where
  live : Int
  e : Int
  debt : Int
  one : Int
  cut : Nat
  a : AcrossRates
  s : FrontRates

def readCut (c : Book) (a : AcrossRates) (s : FrontRates) : CutData :=
  ⟨c.live,c.e,c.debt,c.one,c.f.cut,a,s⟩

def price1 : CutData :=
  ⟨13631417655728,455697493994,7222420052977,696642145519611,6,
    ⟨0,0,0,2603256341821,-32991658781,32991658781,3,32⟩,⟨120000000000,0,32991658781,1207975350350⟩⟩
def price2 : CutData :=
  ⟨50749682315844,1063072977590,-1803907000501,1943583925597501,70,
    ⟨11272359906,2254471981,81160991321,3093297610298,-9506559761631,9623792304650,3,30⟩,⟨120000000000,9506559761631,0,31094217984848⟩⟩
def price3 : CutData :=
  ⟨7518797476807,247301684418,7810395518748,491586319639182,9,
    ⟨1502171626,0,0,1483810106509,-181082348738,190095378493,3,24⟩,⟨120000000000,181082348738,0,0⟩⟩
def price4 : CutData :=
  ⟨14727074671760,136720771467,7922151748116,716733797295832,2,
    ⟨0,0,0,2945182830918,0,0,3,30⟩,⟨120000000000,0,0,0⟩⟩
def price5 : CutData :=
  ⟨30336590802258,705703536073,13200000000,1190462491548401,170,
    ⟨0,0,0,1280000000000,-7115211130714,7115211130714,3,24⟩,⟨120000000000,6260379485060,854831645654,27355932660923⟩⟩
def price6 : CutData :=
  ⟨2355093232935,0,5715334460900,331286156588417,0,
    ⟨0,21027618151,799049489746,1779088876993,-1843851224241,2306458823568,3,28⟩,⟨120000000000,0,2012072169451,4024144338902⟩⟩
def price7 : CutData :=
  ⟨-7986670811366,0,0,-9916097870490,0,
    ⟨0,50384697022,1813849092776,-533849092776,-6671664519000,7679358459432,3,24⟩,⟨120000000000,0,6873203307087,27492813228346⟩⟩
def price8 : CutData :=
  ⟨-5470048165572,0,6046705419713,90998565988366,0,
    ⟨0,0,0,1529096849004,-2334864322326,2334864322326,3,24⟩,⟨120000000000,0,2872846894443,5745693788886⟩⟩

def fits (c : CutData) (t n : Nat) (e d : Int) : Prop :=
  e ≤ c.a.top ∧ scale * (3 * loss32 e d) - (c.live * t + c.e * e + c.debt * d) + c.one -
    (acrossCost c.a 36 t e + exteriorCost c.s n) ≤ c.cut

instance (c : CutData) (t n : Nat) (e d : Int) : Decidable (fits c t n e d) := by
  unfold fits; infer_instance

def remaining (t n : Nat) (e d : Int) : Prop :=
  (e ≤ 20 ∧ (t:Int)+d ≤ 62 ∧ n ≤ 8) ∨
  (e = 22 ∧ (t = 30 ∧ 1 ≤ n ∧ n ≤ 3 ∧ d ≤ 32 ∨ t = 31 ∧ n = 2 ∧ d ≤ 31))

instance (t n : Nat) (e d : Int) : Decidable (remaining t n e d) := by
  unfold remaining; infer_instance

def paid (t n : Nat) (e d : Int) : Prop :=
  fits price1 t n e d ∨ fits price2 t n e d ∨ fits price3 t n e d ∨ fits price4 t n e d ∨
  fits price5 t n e d ∨ fits price6 t n e d ∨ fits price7 t n e d ∨ fits price8 t n e d

instance (t n : Nat) (e d : Int) : Decidable (paid t n e d) := by
  unfold paid; infer_instance

private theorem cost_mono {c : CutData} {t n m : Nat} {e d : Int}
    (l : exteriorCost c.s m ≤ exteriorCost c.s n) (p : fits c t m e d) : fits c t n e d := by
  unfold fits at *
  exact ⟨p.1,by omega⟩

def testGrid (t : Nat) (e d : Int) : Bool :=
  decide (e+8 ≤ d → (e ≤ 18 → t ≤ 28) →
    loss32 e d ≤ 8*d + 508 ∧
    (fits price1 t 0 e d ∨ fits price3 t 0 e d ∨ fits price4 t 0 e d ∨
      ((List.range 40).all (fun n => decide (
        31 ≤ n + t → 8 ≤ 13*(n:Int) → 8 ≤ 7*(n:Int) + 6*(31-(t:Int)) →
        9*(n:Int) + t - 31 ≤ 2*(d-e + ((n:Int)*n)/3) →
        5*(n:Int) ≤ d-e + 2*(((n:Int)*n)/3) →
        remaining t n e d ∨ paid t n e d)) = true)))

theorem grid : [18,20,22,24,26,28,30,32].all (fun i => (List.range 32).all fun j =>
    (List.range 4).all fun k => testGrid (28+k) i (26+(j:Int))) = true := by decide +kernel

private theorem minCost (n : Nat) (hi : n ≤ 39) :
    exteriorCost price1.s 0 ≤ exteriorCost price1.s n ∧
    exteriorCost price3.s 0 ≤ exteriorCost price3.s n ∧
    exteriorCost price4.s 0 ≤ exteriorCost price4.s n := by
  have h : (List.range 40).all (fun i => decide (
      exteriorCost price1.s 0 ≤ exteriorCost price1.s i ∧
      exteriorCost price3.s 0 ≤ exteriorCost price3.s i ∧
      exteriorCost price4.s 0 ≤ exteriorCost price4.s i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))

theorem bounds {e d : Int} {t n : Nat}
    (lo : 18 ≤ e) (hi : e ≤ 32) (even : e % 2 = 0) (gap : e + 8 ≤ d)
    (db : d ≤ 57) (size : 28 ≤ t) (endT : t ≤ 31)
    (skip : e ≤ 18 → t ≤ 28 ∨ 32 ≤ t) (lowN : 31 ≤ n + t) (highN : n ≤ 39)
    (cut : 8 ≤ 13*(n:Int)) (big : 8 ≤ 7*(n:Int) + 6*(31-(t:Int)))
    (lim : 9*(n:Int) + t - 31 ≤ 2*(d-e + ((n:Int)*n)/3))
    (five : 5*(n:Int) ≤ d-e + 2*(((n:Int)*n)/3)) :
    loss32 e d ≤ 8*d + 508 ∧ (remaining t n e d ∨ paid t n e d) := by
  have mem : e ∈ [18,20,22,24,26,28,30,32] := by simp; omega
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    grid e mem) (d-26).toNat (List.mem_range.mpr (by omega))) (t-28)
    (List.mem_range.mpr (by omega))
  rw [show 26 + ((d-26).toNat : Int) = d by omega,show 28+(t-28)=t by omega] at chk
  unfold testGrid at chk
  obtain ⟨loss,cover⟩ := of_decide_eq_true chk gap (by omega)
  obtain ⟨one,three,four⟩ := minCost n highN
  refine ⟨loss,?_⟩
  rcases cover with h|h|h|v
  · exact .inr (.inl (cost_mono one h))
  · exact .inr (.inr (.inr (.inl (cost_mono three h))))
  · exact .inr (.inr (.inr (.inr (.inl (cost_mono four h)))))
  exact of_decide_eq_true (List.all_eq_true.mp v n (List.mem_range.mpr (by omega)))
    lowN cut big lim five

end Erdos151.Order67.Master.Front36
