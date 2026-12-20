import order67_lean.master.BusyBill35
import order67_lean.master.SlopeUse35

/-! A certificate at fixed excess and width. The additional vertex and edge
charges use one shared schedule, so only their global sum is nonnegative. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total base_row all_rates from order67_lean.master.SlopeUse35
variable {G : Host} {e w g : Int} {q : Nat} {P : Prices} {b : Book}

def checkOne (b : Book) (P : Prices) (q : Nat) (g e w : Int) (s : Cell) : Bool :=
  let r := s.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.rates.all fun i => decide (allowed 1 r i)) &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int))) +
    g*((r.d:Int)+r.b) + value 1 1 w r + (s.rates.map (vertex e w r)).sum + addV b r.b r.t ≤ 0)

def arc (b : Book) (s t : Cell) : Int :=
  cost s t + addE b s.base.b s.base.t t.base.b t.base.t

def valid (b : Book) (P : Prices) (cells : List Cell) (q : Nat) (g : Int) (e w : Int) : Bool :=
  decide (0 < 32*P.a + 35*P.h + P.m*(256+e) + ((P.w:Int)+g)*w + (q:Int)*e) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne b P q g e w) &&
  cells.all (fun s => cells.all (fun t => decide (arc b s t + arc b t s ≤ 0)))

def Accepts (e w : Int) : Prop :=
  ∃ b P cells q g, Good b ∧ valid b P cells q g e w = true

private theorem priced (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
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

theorem exclude
    (busy_rows : ∀ {G : Host}, Facts G → Complete G → Reduction.highCount G = 35 →
      Exterior G → ∀ b : Book, Good b →
      0 ≤ Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) +
        Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
          (addE b (Reduction.bareDegree G x) (highBare G x)
            (Reduction.bareDegree G y) (highBare G y)))))
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = e) (hw : Selection.width G = w) (ok : Accepts e w) : False := by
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
  change 32*P.a + 35*P.h + P.m*(256+e) + (P.w:Int)*Selection.width G + (q:Int)*debt G +
    g*Selection.width G + Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) ≤ _ at total
  rw [hw] at total
  have bad := antisymm_total (G := G) (fun x y => arc b (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have bs (x) : (s x).base.b = Reduction.bareDegree G x := (a x).bare
  have ts (x) : (s x).base.t = highBare G x := (a x).high
  simp only [arc,bs,ts,keep_ADD,total_add] at bad
  have busy := busy_rows f done h p b good
  have debtPrice := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans he.ge (internal_le_debt f.free f.cap)) (Int.natCast_nonneg q)
  rw [Int.add_mul] at positive
  omega

end Erdos151.Order67.Master.Spend35.Sloped.Busy
