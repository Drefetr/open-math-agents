import order67_lean.master.Spend37
import order67_lean.master.BusyPoint35
import order67_lean.master.SlopeBill37
import order67_lean.master.SlopeUse37

/-! Low outsiders at a pure twelve. Count the single users at each
high anchor as one plus an indicator for double occupancy. Low anchors
can pay for their single users out of their own bare incidences. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Busy
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.single Pure.single_bound Pure.anchor Pure.marked_zero Pure.count_single
  from order67_lean.lowerprices.Pure

noncomputable def supply (G : Host) (y : V) : Int :=
  2*((Reduction.bareDegree G y:Int)-highBare G y) +
    (if Reduction.bareDegree G y < 6 then 2*((Reduction.bareDegree G y:Int)-highBare G y) else 0)

private theorem single_pay {G : Host} {x : V} (cap : Cap G)
    (pure : degree G x = Reduction.bareDegree G x) (hx : Reduction.bareDegree G x = 12) :
    2 * Pay.clipBare G x + 2 * Exterior41.total (fun y => (count (Pure.single G x y) : Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2 * ((highBare G x:Int) + count (double35 G x)) := by
  have hi : high G x := by unfold high; omega
  change _ ≤ _ + 2 * ((count (fun y => Reduction.Bare G x y ∧ high G y) : Int) + _)
  unfold Pay.clipBare
  rw [← indicator,← indicator,← total_mul,← total_mul,← total_add,← total_add,
    ← total_mul,← total_add]
  apply Exterior41.total_le
  intro y
  by_cases a : Reduction.Bare G x y
  · obtain ⟨top,low⟩ := Pure.single_bound cap a
    rw [hx] at top
    rw [show Pay.highBare G y = highBare G y by rfl]
    by_cases b : high G y
    · have nb : ¬ Reduction.bareDegree G y < 6 := Nat.not_lt.mpr b
      simp only [double35,keep,supply,hi,b,a,a.1,nb,not_true_eq_false,and_false,
        true_and,if_pos]
      split <;> omega
    have lt : Reduction.bareDegree G y < 6 := Nat.lt_of_not_ge b
    simp only [double35,keep,supply,hi,b,a,a.1,lt,not_true_eq_false,
      and_false,false_and,if_pos]
    omega
  have e : ¬ G.adj x y := fun t => a (Pure.anchor pure t)
  have z : count (Pure.single G x y) = 0 := count_empty fun _ s => e s.2.2.1
  simp [double35,keep,e,a,z]

theorem low_bill {G : Host} {x : V} (f : Facts G) (p : Exterior G)
    (h : Reduction.highCount G = 37) (hx : Reduction.bareDegree G x = 12) :
    4*(18+(highBare G x:Int)) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (supply G y)) +
      2*((highBare G x:Int)+count (double35 G x)+2*noContact G x) := by
  have hi : high G x := by unfold high; omega
  have pure := p.pure x (fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hi)
  have width := Pay.lowOut_eq G x
  simp only [Pure.marked_zero pure,keep,hi,not_true_eq_false,if_false,pure,hx,h,
    show Pay.highBare G x = highBare G x by rfl] at width
  have pay := Exterior41.total_le (Pure.count_single G x)
  rw [total_keep,total_add,total_add,total_mul,total_mul,total_mul,indicator,
    transpose (fun v y => keep (Pure.single G x y v) 1)] at pay
  simp only [indicator] at pay
  have budget := single_pay f.cap pure hx
  rw [Pay.clipBare_eq] at budget
  rw [show noContact G x = count (Pure.zeros G x) by rfl]
  omega

end Erdos151.Order67.Master.Spend37.Sloped.Busy

/-! At a pure twelve, two single users at a high anchor constrain
each uncovered outsider. A schedule of three prices records these uses. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Busy

structure Book where
  z0 : Nat
  z1 : Nat
  z2 : Nat
  fee : Nat → Nat
  cap : Nat → Int

def rate (b : Book) (t : Nat) : Int :=
  (if t ≤ 0 then (b.z0 : Int) else 0) +
  (if t ≤ 1 then (b.z1 : Int) else 0) +
  (if t ≤ 2 then (b.z2 : Int) else 0)

def cutoff (k z : Nat) : Nat := 13 - (k+z+if z = 3 then 1 else 0)

def Good (n : Nat) (b : Book) : Prop :=
  (List.range 13).all (fun t => (List.range (t+1)).all fun k =>
    (List.range 4).all fun z => decide (
      (z = 3 → k ≤ n) →
      (b.fee t : Int)*(2*((t:Int)+k+2*z)) ≤ b.cap t)) = true

instance (n : Nat) (b : Book) : Decidable (Good n b) := by unfold Good; infer_instance

def addV (b : Book) (d t : Nat) : Int :=
  if d = 12 then b.cap t - (b.fee t:Int)*(4*(18+(t:Int)))
  else 0

def addE (b : Book) (d t d' t' : Nat) : Int :=
  if d = 12 then (b.fee t:Int)*(2*((d':Int)-t') +
    (if d' < 6 then 2*((d':Int)-t') else 0)) else 0

end Erdos151.Order67.Master.Spend37.Sloped.Busy

/-! Two ways of summing the charges at uncovered low vertices. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Busy
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

def CapDoubles (G : Host) (n : Nat) : Prop :=
  ∀ x, Reduction.bareDegree G x = 12 → noContact G x = 3 → count (double35 G x) ≤ n

variable {n : Nat}

theorem price_root (f : Facts G) (_done : Complete G) (_p : Exterior G)
    (b : Book) (ok : Good n b) (bound : CapDoubles G n) (hx : Reduction.bareDegree G x = 12) :
    (b.fee (highBare G x) : Int) *
      (2*((highBare G x:Int)+count (double35 G x)+2*noContact G x)) ≤
      b.cap (highBare G x) := by
  let z := noContact G x
  let k := count (double35 G x)
  have hz : z ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : k ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  have ht := highBare_le G x
  have test := List.all_eq_true.mp ok (highBare G x) (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp test k (List.mem_range.mpr (by omega))
  have price := of_decide_eq_true (List.all_eq_true.mp row z (List.mem_range.mpr (by omega)))
  exact price (bound x hx)

private theorem measured (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 37)
    (p : Exterior G) (b : Book) (ok : Good n b) (bound : CapDoubles G n) (x : V) :
    0 ≤
      addV b (Reduction.bareDegree G x) (highBare G x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) := by
  by_cases hx : Reduction.bareDegree G x = 12
  · have mass := Int.mul_le_mul_of_nonneg_left (low_bill f p h hx)
      (Int.natCast_nonneg (b.fee (highBare G x)))
    rw [Int.mul_add (↑(b.fee (highBare G x)) : Int) (Exterior41.total _)] at mass
    have price := price_root f done p b ok bound hx
    have eq : Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) =
        (b.fee (highBare G x) : Int)*Exterior41.total
          (fun y => keep (Reduction.Bare G x y) (supply G y)) := by
      rw [← total_mul]
      apply Exterior41.total_congr
      intro y
      by_cases e : Reduction.Bare G x y <;> simp [addE,hx,keep,e,supply]
    rw [eq]
    rw [addV,if_pos hx]
    omega
  simp [addV,addE,hx,keep,total_zero]

theorem busy_rows (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 37)
    (p : Exterior G) (b : Book) (ok : Good n b) (bound : CapDoubles G n) :
    0 ≤ Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))) := by
  have total := Exterior41.total_le (measured f done h p b ok bound)
  rw [total_add,total_zero] at total
  exact total

end Erdos151.Order67.Master.Spend37.Sloped.Busy

/-! A certificate at fixed excess and width. The additional vertex and edge
charges use one shared schedule, so only their global sum is nonnegative. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Busy
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total base_row all_rates from order67_lean.master.SlopeUse37
variable {G : Host} {e w g : Int} {q : Nat} {P : Prices} {b : Book}

def checkOne (b : Book) (P : Prices) (q : Nat) (g e w : Int) (s : Cell) : Bool :=
  let r := s.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.rates.all fun i => decide (allowed 2 r i)) &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int))) +
    g*((r.d:Int)+r.b) + value 2 2 w r + (s.rates.map (vertex e w r)).sum + addV b r.b r.t ≤ 0)

def arc (b : Book) (s t : Cell) : Int :=
  cost s t + addE b s.base.b s.base.t t.base.b t.base.t

def valid (b : Book) (P : Prices) (cells : List Cell) (q : Nat) (g : Int) (e w d : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne b P q g e w) &&
  cells.all (fun s => cells.all (fun t => decide (arc b s t + arc b t s ≤ 0)))

def Accepts (n : Nat) (e w d : Int) : Prop :=
  ∃ b P cells q g, Good n b ∧ valid b P cells q g e w d = true

private theorem priced (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 37) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 2 2) (slope : PlainBound G 2)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Cell) (a : ∀ x, At G x (s x).base) (x : V)
    (ok : checkOne b P q g e w (s x) = true) :
    term P (s x).base +
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
      g*((degree G x:Int)+Reduction.bareDegree G x) +
      addV b (Reduction.bareDegree G x) (highBare G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
  simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rt,cl⟩,pri⟩,rates⟩,bound⟩ := ok
  have base := base_row f done part h p pr root ub (fun y => (s y).base) a x rt cl pri
  have charge := all_rates part slope low ub (fun y => (s y).base) a x (s x).rates rates
  unfold edge at charge
  have debt : (if 6 ≤ (s x).base.b then 0 else (q:Int)*(5-((s x).base.b:Int))) =
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) := by
    rw [(a x).bare]
    by_cases y : high G x
    · have off := (part x).mpr y
      change 6 ≤ Reduction.bareDegree G x at y
      simp [y,keep,off]
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    simp [y,keep,on]
  rw [debt] at bound
  simp only [cost,Spend34.Sloped.cost,keep_ADD,total_add,(a x).deg,(a x).bare,(a x).high] at bound ⊢
  omega

theorem exclude {n : Nat} {d : Int} (bound : CapDoubles G n)
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 2 2) (slope : PlainBound G 2)
    (he : exc (J G) = e) (hw : Selection.width G = w) (hd : d ≤ debt G) (ok : Accepts n e w d) : False := by
  obtain ⟨b,P,cells,q,g,good,hp⟩ := ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨positive,dom⟩,one⟩,pairs⟩ := hp
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have existsCell (x : V) : ∃ s ∈ cells, At G x s.base := by
    have list : (cells.map (fun c => c.base)).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := cells.map (fun c => c.base)}) f stop p part list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let r := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsCell x)).2
  have total := Exterior41.total_le
    (fun x => priced f done part h p pr root slope he.ge hw.le s a x (one _ (mem x)))
  rw [total_add,total_add,total_add,total_mul,total_mul,← debt_eq,
    term_total f h p part P r a,he] at total
  change 30*P.a + 37*P.h + P.m*(240+e) + (P.w:Int)*Selection.width G + (q:Int)*debt G +
    g*Selection.width G + Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) ≤ _ at total
  rw [hw] at total
  have bad := antisymm_total (G := G) (fun x y => arc b (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have bs (x) : (s x).base.b = Reduction.bareDegree G x := (a x).bare
  have ts (x) : (s x).base.t = highBare G x := (a x).high
  simp only [arc,bs,ts,keep_ADD,total_add] at bad
  have busy := busy_rows f done h p b good bound
  have debtPrice := Int.mul_le_mul_of_nonneg_left
    hd (Int.natCast_nonneg q)
  rw [Int.add_mul] at positive
  omega

end Erdos151.Order67.Master.Spend37.Sloped.Busy
