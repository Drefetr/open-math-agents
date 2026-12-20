import order67_lean.lower33.Lower33
import order67_lean.lowerprices.Catalog

/-! Simultaneous integral payments for the lower price systems.
Both transfers use ordered pairs of actual vertices. -/
namespace Erdos151.Order67.LowerPrices.Pay
open Reduction Exterior41
open scoped Classical
noncomputable section
variable {G : Host}

def outsider (G : Host) (v x : V) : Prop := x ≠ v ∧ ¬ G.adj v x

def B (G : Host) (v x : V) := count fun y => G.adj v y ∧ Bare G x y

/-- Nonisolated vertices in the common neighbourhood. -/
def U (G : Host) (v x : V) :=
  count fun y => G.adj v y ∧ G.adj x y ∧ ∃ z, G.adj v z ∧ G.adj x z ∧ G.adj y z

def cost (G : Host) (v x : V) : Int := 2 * (B G v x : Int) + U G v x

/-- v sends a bare rebate to x. -/
def rebate (G : Host) (v x : V) :=
  keep (¬ high G v ∧ outsider G v x ∧ high G x) (max 0 (4 - 2 * (B G v x : Int)))

/-- x sends its excess to v. -/
def charge (G : Host) (v x : V) :=
  keep (5 ≤ degree (marked G) v ∧ outsider G v x ∧ ¬ high G x) (max 0 (cost G v x - 4))

def sigma (G : Host) (v : V) := Exterior41.total fun x => rebate G v x
def tau (G : Host) (x : V) := Exterior41.total fun v => rebate G v x
def slack (G : Host) (v : V) := sigma G v + tau G v
def incoming (G : Host) (v : V) := Exterior41.total fun x => charge G v x
def outgoing (G : Host) (x : V) := Exterior41.total fun v => charge G v x
def need (G : Host) (x : V) := keep (¬ high G x ∧ degree G x = 13) 1

theorem exchange (G : Host) : Exterior41.total (sigma G) = Exterior41.total (tau G) :=
  transpose (rebate G)
theorem flow (G : Host) : Exterior41.total (outgoing G) = Exterior41.total (incoming G) :=
  (transpose (charge G)).symm

private theorem constant (z : Int) : Exterior41.total (fun _ => z) = 67 * z := by
  have h := total_keep (fun _ => True) z
  simpa [keep,count_all] using h

private theorem sum_bounds {f : V → Int} {u : Int} (b : ∀ v, 0 ≤ f v ∧ f v ≤ u) :
    0 ≤ Exterior41.total f ∧ Exterior41.total f ≤ 67 * u := by
  rw [← constant]
  exact ⟨Int.le_trans (Int.le_of_eq total_zero.symm) (total_le fun x => (b x).1),
    total_le fun x => (b x).2⟩

private theorem rebate_bounds (G : Host) (v x : V) :
    0 ≤ rebate G v x ∧ rebate G v x ≤ 4 := by
  unfold rebate keep
  split <;> omega

theorem slack_bounds (G : Host) (v : V) : 0 ≤ slack G v ∧ slack G v ≤ 67 * 8 := by
  have a := sum_bounds (f := fun x => rebate G v x) fun x => rebate_bounds G v x
  have b := sum_bounds fun x => rebate_bounds G x v
  unfold slack sigma tau
  omega

theorem slack_high {x : V} (h : high G x) : slack G x = tau G x := by
  simp [slack,sigma,rebate,keep,h]
theorem slack_low {x : V} (h : ¬ high G x) : slack G x = sigma G x := by
  simp [slack,tau,rebate,keep,h]

theorem cost_bounds (k : K4Free G) (cap : Cap G) (v x : V) :
    0 ≤ cost G v x ∧ cost G v x ≤ 39 := by
  have b : B G v x ≤ degree G v := count_mono fun _ h => h.1
  have u : U G v x ≤ degree G v := count_mono fun _ h => h.1
  have := degree_le k cap v
  unfold cost
  omega

private theorem charge_bounds (k : K4Free G) (cap : Cap G) (v x : V) :
    0 ≤ charge G v x ∧ charge G v x ≤ 39 := by
  have := cost_bounds k cap v x
  unfold charge keep
  split <;> omega

theorem incoming_bounds (k : K4Free G) (cap : Cap G) (v : V) :
    0 ≤ incoming G v ∧ incoming G v ≤ 67*39 :=
  sum_bounds (charge_bounds k cap v)

theorem eligible_receive (k : K4Free G) (cap : Cap G) {v : V}
    (pos : 0 < incoming G v) : bareDegree G v ≤ 8 := by
  have deg := degree_le k cap v
  have split := degree_split G v
  by_cases h : 5 ≤ degree (marked G) v
  · omega
  simp [incoming,charge,keep,h] at pos

def highBare (G : Host) (x : V) := count fun y => Bare G x y ∧ high G y
def highMarked (G : Host) (x : V) := count fun y => (marked G).adj x y ∧ high G y
def lowOut (G : Host) (x v : V) := outsider G x v ∧ ¬ high G v

theorem lowOut_eq (G : Host) (x : V) :
    (count (lowOut G x) : Int) =
      67 - highCount G - degree G x + highBare G x + highMarked G x - keep (¬ high G x) 1 := by
  have c := constant 1
  have eq : Exterior41.total (fun _ => 1) + (highBare G x : Int) + highMarked G x =
      (count (lowOut G x) : Int) + highCount G + degree G x +
        (count (fun v => v = x ∧ ¬ high G x) : Int) := by
    unfold highBare highMarked highCount degree
    simp only [← indicator, ← total_add]
    apply total_congr
    intro v
    by_cases e : v = x
    · subst v
      simp [lowOut,outsider,Bare,marked,high,keep,G.loopless]
      split <;> omega
    by_cases a : G.adj x v <;> by_cases h : 6 ≤ bareDegree G v <;>
      by_cases z : Common G x v <;> simp [lowOut,outsider,Bare,marked,high,keep,e,a,h,z]
  have single : (count (fun v => v = x ∧ ¬ high G x) : Int) = keep (¬ high G x) 1 := by
    by_cases h : high G x
    · rw [count_empty (fun _ a => a.2 h)]
      simp [keep,h]
    · simp [keep,h,count_singleton]
  omega

def dmax (G : Host) (y : V) : Int :=
  if bareDegree G y = degree G y then bareDegree G y else 13

def backCredit (G : Host) (x : V) :=
  Exterior41.total fun y => keep (Bare G x y) (dmax G y - highBare G y)

theorem reverse_count (k : K4Free G) (cap : Cap G) (x : V) :
    Exterior41.total (fun v => keep (lowOut G x v) (B G v x : Int)) ≤ backCredit G x := by
  unfold B backCredit
  simp only [← indicator,take_out]
  rw [transpose]
  apply total_le
  intro y
  have eq : Exterior41.total (fun v => keep (lowOut G x v)
        (keep (G.adj v y ∧ Bare G x y) 1)) =
      keep (Bare G x y) (count (fun v => lowOut G x v ∧ G.adj y v) : Int) := by
    rw [← indicator,take_out]
    apply total_congr
    intro v
    have sym := propext (show G.adj v y ↔ G.adj y v from ⟨fun e => G.symm e,fun e => G.symm e⟩)
    by_cases l : lowOut G x v <;> by_cases b : Bare G x y <;> simp [keep,l,b,sym]
  rw [eq]
  have bound : count (fun v => lowOut G x v ∧ G.adj y v) + highBare G y ≤ degree G y :=
    count_disjoint_le (fun _ a => a.2) (fun _ b => b.1.1) (fun _ a b => a.1.2 b.2)
  have := degree_le k cap y
  by_cases h : Bare G x y <;> simp [keep,h]
  unfold dmax
  split <;> omega

/-- Exactly the historical back row after multiplying bare credits by two. -/
theorem back (k : K4Free G) (cap : Cap G) {x : V} (h : high G x) :
    4 * (67 - (highCount G : Int) - degree G x + highBare G x + highMarked G x) ≤
      slack G x + 2 * backCredit G x := by
  have e := lowOut_eq G x
  rw [show keep (¬ high G x) 1 = 0 by simp [keep,h],Int.sub_zero] at e
  rw [← e,slack_high h]
  have bound := Int.mul_le_mul_of_nonneg_left (reverse_count k cap x) (by decide : (0:Int) ≤ 2)
  apply Int.le_trans _ (Int.add_le_add_left bound (tau G x))
  unfold tau
  rw [Int.mul_comm,← total_keep,← total_mul,← total_add]
  apply total_le
  intro v
  have sym : outsider G x v ↔ outsider G v x :=
    ⟨fun ⟨n,a⟩ => ⟨Ne.symm n,fun b => a (G.symm b)⟩,
     fun ⟨n,a⟩ => ⟨Ne.symm n,fun b => a (G.symm b)⟩⟩
  by_cases l : high G v <;> by_cases a : outsider G v x <;>
    simp [lowOut,rebate,h,keep,sym,a,l] <;> omega

/-- One of three repairs is selected only where receiving does not meet demand. -/
structure Use where
  both : Int
  raw : Int
  pool : Int

def Use.size (a : Use) := a.both + a.raw + a.pool

def repairs (G : Host) (raw clip : V → Int) (x : V) : Use :=
  if 0 < incoming G x ∨ need G x = 0 then ⟨0,0,0⟩
  else if 1 ≤ raw x ∧ 1 + sigma G x ≤ clip x then ⟨1,0,0⟩
  else if 6 ≤ raw x then ⟨0,1,0⟩
  else ⟨0,0,1⟩

/-- Residual supplies above the two floors, before spending any rebate. -/
structure Funding (G : Host) (raw clip : V → Int) : Prop where
  rawFund : ∀ x, incoming G x ≤ raw x
  clipFund : ∀ x, incoming G x + sigma G x ≤ clip x
  pick : ∀ x, need G x = 1 →
    (1 ≤ raw x ∧ 1 + sigma G x ≤ clip x) ∨ 6 ≤ raw x ∨ 6 ≤ outgoing G x

structure LocalRows (G : Host) (x : V) (raw clip : Int) (a : Use) : Prop where
  positive : 0 ≤ a.both ∧ 0 ≤ a.raw ∧ 0 ≤ a.pool
  draw : 6 * a.pool ≤ outgoing G x
  rawRow : a.both + 6 * a.raw + incoming G x ≤ raw
  clipRow : a.both + incoming G x + sigma G x ≤ clip
  demand : need G x ≤ a.size + incoming G x
  single : a.size ≤ need G x
  eligible : 0 < a.size → ¬ high G x ∧ bareDegree G x ≠ degree G x

variable {raw clip : V → Int}

theorem localRows (k : K4Free G) (cap : Cap G) (fund : Funding G raw clip) (x : V) :
    LocalRows G x (raw x) (clip x) (repairs G raw clip x) := by
  have i := (incoming_bounds k cap x).1
  have o : 0 ≤ outgoing G x := (sum_bounds fun y => charge_bounds k cap y x).1
  have r := fund.rawFund x
  have c := fund.clipFund x
  have p := fund.pick x
  have n : need G x = 0 ∨ need G x = 1 := by unfold need keep; split <;> omega
  have e : need G x = 1 → ¬ high G x ∧ bareDegree G x ≠ degree G x := by
    unfold need keep high
    split <;> omega
  unfold repairs
  split
  · constructor <;> simp only [Use.size] <;> omega
  split
  · constructor <;> simp only [Use.size] <;> first | omega | exact fun _ => e (by omega)
  split <;> constructor <;> simp only [Use.size] <;> first | omega | exact fun _ => e (by omega)

structure Allocated (G : Host) (raw clip : V → Int) : Prop where
  exchange : Exterior41.total (sigma G) = Exterior41.total (tau G)
  flow : 6 * Exterior41.total (fun x => (repairs G raw clip x).pool) ≤
    Exterior41.total (incoming G)
  localRows : ∀ x, LocalRows G x (raw x) (clip x) (repairs G raw clip x)
  back : ∀ x, high G x →
    4 * (67 - (highCount G : Int) - degree G x + highBare G x + highMarked G x) ≤
      slack G x + 2 * backCredit G x
  slackPos : ∀ x, 0 ≤ slack G x
  receivePos : ∀ x, 0 ≤ incoming G x
  receiveEligible : ∀ x, 0 < incoming G x → bareDegree G x ≤ 8
  slackMass : Exterior41.total (slack G) ≤ 8 * 67 * 67
  receiveMass : Exterior41.total (incoming G) ≤ 39 * 67 * 67
  repairMass : Exterior41.total (fun x => (repairs G raw clip x).size) ≤ 67

theorem allocation (k : K4Free G) (cap : Cap G) (fund : Funding G raw clip) :
    Allocated G raw clip := by
  have l := localRows k cap fund
  refine ⟨exchange G, ?_, l, fun _ h => back k cap h, fun x => (slack_bounds G x).1,
    fun x => (incoming_bounds k cap x).1, fun _ => eligible_receive k cap,
    (sum_bounds (slack_bounds G)).2, (sum_bounds (incoming_bounds k cap)).2, ?_⟩
  · rw [← flow G,← total_mul]
    exact total_le fun x => (l x).draw
  · rw [show (67 : Int) = Exterior41.total (fun _ => 1) by rw [constant,Int.mul_one]]
    apply total_le
    intro x
    apply Int.le_trans (l x).single
    unfold need keep
    split <;> omega

/-! Recover the supplies from the coefficients of the edge and vertex columns.
M v is the incoming sum of marked units at v. -/
def rawBare (G : Host) (v : V) :=
  Exterior41.total fun y => keep (G.adj v y) ((bareDegree G y : Int) - keep (Bare G v y) 1)

def clipBare (G : Host) (v : V) :=
  Exterior41.total fun y => keep (G.adj v y)
    ((bareDegree G y : Int) - highBare G y - keep (Bare G v y ∧ ¬ high G v) 1)

def highOut (G : Host) (v x : V) := outsider G v x ∧ high G x

def rawSupply (G : Host) (M : V → Int) (v : V) := M v + 2 * rawBare G v

def clipSupply (G : Host) (M : V → Int) (v : V) :=
  M v + 2 * clipBare G v +
    4 * ((highCount G : Int) - keep (high G v) 1 - highBare G v - highMarked G v)

private theorem bare_flip (G : Host) (x y : V) : Bare G x y ↔ Bare G y x :=
  ⟨fun ⟨a,h⟩ => ⟨G.symm a,fun ⟨z,b,c⟩ => h ⟨z,c,b⟩⟩,
   fun ⟨a,h⟩ => ⟨G.symm a,fun ⟨z,b,c⟩ => h ⟨z,c,b⟩⟩⟩

private theorem outs (G : Host) (v : V) (S : Set67) :
    Exterior41.total (fun x => keep (outsider G v x ∧ S x) (B G v x : Int)) =
    Exterior41.total (fun y => keep (G.adj v y)
      ((count (fun x => Bare G y x ∧ S x) : Int) - keep (Bare G v y ∧ S v) 1)) := by
  unfold B
  simp only [← indicator,take_out]
  rw [transpose]
  apply total_congr
  intro y
  by_cases a : G.adj v y
  · have eq : keep (Bare G v y ∧ S v) 1 =
        Exterior41.total (fun x => keep (x = v ∧ Bare G v y ∧ S v) 1) := by
      rw [indicator]
      by_cases h : Bare G v y ∧ S v
      · simp [h,count_singleton,keep]
      rw [count_empty (fun _ k => h k.2)]
      simp [keep,h]
    rw [eq,← total_sub]
    simp only [keep,a,true_and,if_true]
    apply total_congr
    intro x
    by_cases e : x = v
    · subst x
      simp [outsider,bare_flip G v y]; split <;> omega
    by_cases b : Bare G y x
    · have out : outsider G v x := ⟨e,fun t => b.2 ⟨v,a,t⟩⟩
      simp [out,e,bare_flip G x y,b]
    simp [e,bare_flip G x y,b]
  · simp [keep,a]

theorem rawBare_eq (G : Host) (v : V) : rawBare G v =
    Exterior41.total (fun x => keep (outsider G v x) (B G v x : Int)) := by
  simpa [rawBare,bareDegree] using (outs G v (fun _ => True)).symm

theorem clipBare_eq (G : Host) (v : V) : clipBare G v =
    Exterior41.total (fun x => keep (lowOut G v x) (B G v x : Int)) := by
  unfold lowOut
  rw [outs]
  unfold clipBare
  apply total_congr
  intro y
  have eq : (bareDegree G y : Int) - highBare G y =
      count (fun x => Bare G y x ∧ ¬ high G x) := by
    unfold bareDegree highBare
    rw [← indicator,← indicator,← indicator,← total_sub]
    apply total_congr
    intro x
    by_cases b : Bare G y x <;> by_cases h : high G x <;> simp [keep,b,h]
  rw [eq]

theorem highOut_eq (G : Host) (v : V) : (count (highOut G v) : Int) =
    highCount G - keep (high G v) 1 - highBare G v - highMarked G v := by
  have eq : (count (highOut G v) : Int) + count (lowOut G v) + degree G v +
      count (fun x => x = v) = 67 := by
    unfold degree
    rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_add,← total_add,
      show (67:Int) = Exterior41.total (fun _ => 1) by rw [constant,Int.mul_one]]
    apply total_congr
    intro x
    by_cases e : x = v
    · subst x
      simp [highOut,lowOut,keep,outsider,G.loopless]
    by_cases a : G.adj v x <;> by_cases h : high G x <;>
      simp [highOut,lowOut,keep,outsider,e,a,h]
  rw [lowOut_eq,count_singleton] at eq
  by_cases h : high G v <;> simp [keep,h] at eq ⊢ <;> omega

def basic (G : Host) (v : V) :=
  Exterior41.total fun x => keep (outsider G v x) (min 4 (cost G v x))

def fuel (G : Host) (v : V) :=
  Exterior41.total fun x => keep (outsider G v x) (max 0 ((B G v x : Int) - 2))

def UnitsCover (G : Host) (M : V → Int) : Prop :=
  ∀ v, Exterior41.total (fun x => keep (outsider G v x) (U G v x : Int)) ≤ M v

variable {M : V → Int}

theorem basic_raw (u : UnitsCover G M) (v : V) :
    basic G v + incoming G v ≤ rawSupply G M v ∧
    basic G v + 2 * fuel G v ≤ rawSupply G M v := by
  have h := Int.add_le_add_right (u v) (2 * rawBare G v)
  constructor <;> apply Int.le_trans _ h
  · unfold basic incoming
    rw [rawBare_eq,← total_mul,← total_add,← total_add]
    apply total_le
    intro x
    by_cases a : outsider G v x <;> simp [charge,cost,keep,a]
    split <;> omega
  · unfold basic fuel
    rw [rawBare_eq,← total_mul,← total_mul,← total_add,← total_add]
    apply total_le
    intro x
    by_cases a : outsider G v x <;> simp [cost,keep,a] <;> omega

theorem basic_clip (u : UnitsCover G M) (v : V) :
    basic G v + incoming G v + sigma G v ≤ clipSupply G M v := by
  unfold clipSupply
  rw [← highOut_eq]
  apply Int.le_trans _ (Int.add_le_add_right (Int.add_le_add_right (u v) _) _)
  unfold basic incoming sigma
  rw [clipBare_eq,← indicator,← total_mul,← total_mul,
    ← total_add,← total_add,← total_add,← total_add]
  apply total_le
  intro x
  by_cases a : outsider G v x <;> by_cases h : high G x <;>
    simp [cost,keep,lowOut,highOut,charge,rebate,a,h] <;> split <;> omega

theorem transfer {v : V} (low : ¬ high G v) :
    rawSupply G M v + sigma G v ≤ clipSupply G M v + 2 * fuel G v := by
  unfold rawSupply clipSupply sigma fuel
  rw [rawBare_eq,clipBare_eq,← highOut_eq,← indicator]
  simp only [Int.add_assoc]
  apply Int.add_le_add_left
  rw [← total_mul,← total_mul,← total_mul,← total_mul,← total_add,← total_add,← total_add]
  apply total_le
  intro x
  by_cases a : outsider G v x <;> by_cases h : high G x <;>
    simp [keep,lowOut,highOut,rebate,a,h,low] <;> omega

def rawResidual (G : Host) (M : V → Int) (v : V) :=
  rawSupply G M v - (rawFloor (degree G v) (bareDegree G v) (highBare G v) : Int)

def clipResidual (G : Host) (M : V → Int) (v : V) :=
  clipSupply G M v -
    (clipFloor (highCount G) (degree G v) (bareDegree G v) (highBare G v) : Int)

/-- These are the local contact estimates before reversal or repair. -/
structure Floors (G : Host) (M : V → Int) : Prop where
  basicFloor : ∀ v, bareDegree G v ≤ 8 →
    (contacts (degree G v) (bareDegree G v) : Int) ≤ basic G v
  heavyRaw : ∀ v, 9 ≤ bareDegree G v → 0 ≤ rawResidual G M v
  heavyClip : ∀ v, 9 ≤ bareDegree G v → 0 ≤ clipResidual G M v

/-- The local reverse-six and private assignment step on a tight low root.
The left branch is the resulting scalar inequality from a private assignment. -/
def FuelSplit (G : Host) (M : V → Int) : Prop :=
  ∀ v, ¬ high G v → degree G v = 13 → incoming G v = 0 →
    fuel G v ≤ 2 → rawSupply G M v = 186 + 2 * fuel G v →
    (18 * (80 - 2 * fuel G v) + 3 * (186 + 2 * fuel G v) ≤
      624 + 13 * 99 + 5 * (bareDegree G v : Int)) ∨ 6 ≤ outgoing G v

private theorem small_floors {b : Nat} (h : b ≤ 8) (H d t : Nat) :
    rawFloor d b t = contacts d b ∧ clipFloor H d b t = contacts d b := by
  constructor
  · unfold rawFloor
    split
    · omega
    split
    · rfl
    split <;> first | rfl | omega
  · unfold clipFloor
    split
    · rfl
    split <;> first | rfl | omega

private theorem basic13 {b : Nat} (h : b ≤ 5) : contacts 13 b = 186 := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cover (k : K4Free G) (cap : Cap G) (u : UnitsCover G M) (f : Floors G M)
    (v : V) : incoming G v ≤ rawResidual G M v ∧
    incoming G v + sigma G v ≤ clipResidual G M v := by
  by_cases h : bareDegree G v ≤ 8
  · have b := f.basicFloor v h
    have a := (basic_raw u v).1
    have c := basic_clip u v
    unfold rawResidual clipResidual
    rw [(small_floors h (highCount G) _ _).1,(small_floors h _ _ _).2]
    omega
  have i := (incoming_bounds k cap v).1
  have j : ¬ 0 < incoming G v := fun e => h (eligible_receive k cap e)
  have hv : high G v := by unfold high; omega
  have z : sigma G v = 0 := by simp [sigma,rebate,keep,hv]
  have r := f.heavyRaw v (by omega)
  have c := f.heavyClip v (by omega)
  omega

theorem funded (k : K4Free G) (cap : Cap G) (u : UnitsCover G M) (f : Floors G M)
    (s : FuelSplit G M) : Allocated G (rawResidual G M) (clipResidual G M) := by
  have cov := cover k cap u f
  apply allocation k cap
  refine ⟨fun x => (cov x).1,fun x => (cov x).2,?_⟩
  intro v n
  have req : ¬ high G v ∧ degree G v = 13 := by
    unfold need keep at n
    split at n
    · assumption
    · omega
  have b : bareDegree G v ≤ 5 := by unfold high at req; omega
  have small : bareDegree G v ≤ 8 := by omega
  have r := f.basicFloor v small
  have c := cov v
  have i := (incoming_bounds k cap v).1
  have g := (basic_raw u v).2
  have t := transfer (M := M) req.1
  have sf := small_floors small (highCount G) (degree G v) (highBare G v)
  unfold rawResidual clipResidual at c ⊢
  rw [sf.1,sf.2] at c ⊢
  rw [req.2,basic13 b] at r c ⊢
  by_cases h : 1 ≤ rawSupply G M v - 186 ∧ 1 + sigma G v ≤ clipSupply G M v - 186
  · left; omega
  right
  by_cases a : 6 ≤ rawSupply G M v - 186
  · left; omega
  right
  have p : 0 ≤ fuel G v := by
    rw [← total_zero]
    apply total_le
    intro x
    unfold keep
    split <;> omega
  have z := s v req.1 req.2 (by omega) (by omega) (by omega)
  omega

end
end Erdos151.Order67.LowerPrices.Pay
