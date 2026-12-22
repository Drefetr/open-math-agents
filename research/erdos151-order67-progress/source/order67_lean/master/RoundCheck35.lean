import order67_lean.master.RoundBounds35
import order67_lean.master.SparseRows35

/-! Combine the sparse occupancy prices with the integral bounds. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy.Rounded
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private keep_ADD keep_MUL from order67_lean.master.PurePrices
open private keep_sub from order67_lean.master.SlopeCheck34
open private covers term_total from order67_lean.master.SlopeUse35
open private priced from order67_lean.master.BusyCheck35
variable {G : Host} {b : Book} {j : Fees} {P : Prices} {q : Nat} {g : Int}

private def col (j : Fees) (s t : Cell) : Int :=
  cost s t - price j s.base.b s.base.t * weight t.base.b t.base.d

private theorem priced_cut (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = 1378)
    (s : V → Cell) (a : ∀ x, At G x (s x).base) (x : V)
    (ok : checkOne b (Spend34.Sloped.shift P
      (price j (s x).base.b (s x).base.t * cut (s x).base.b (s x).base.t))
      q g 22 1378 (s x) = true) :
    term P (s x).base +
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
      g*((degree G x:Int)+Reduction.bareDegree G x) +
      addV b (Reduction.bareDegree G x) (highBare G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (col j (s x) (s y))) := by
  have base := priced f done part h p pr root slope he.ge hw.le s a x ok
  have extra := rounded f done part h p pr slope he hw j x
  have shift (m : Int) : term (Spend34.Sloped.shift P m) (s x).base =
      term P (s x).base + m := by
    simp only [term,Spend34.Sloped.shift]
    split <;> omega
  rw [shift,(a x).bare,(a x).high] at base
  have bs (y) := (a y).bare
  have ds (y) := (a y).deg
  simp only [col,bs,ds,(a x).high,keep_sub,keep_MUL,total_sub,total_mul,neighbours,Selection.bareNet]
    at base extra ⊢
  omega

theorem exclude
    (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8)
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = 1378) (ok : Accepts) : False := by
  obtain ⟨b,j,P,cells,q,g,good,hp⟩ := ok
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
    (fun x => priced_cut f done part h p pr root slope he hw s a x (one _ (mem x)))
  rw [total_add,total_add,total_add,total_mul,total_mul,← debt_eq,
    term_total f h p part P r a,he] at total
  change 32*P.a + 35*P.h + P.m*(256+22) + (P.w:Int)*Selection.width G + (q:Int)*debt G +
    g*Selection.width G + Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) ≤ _ at total
  rw [hw] at total
  have bad := antisymm_total (G := G) (fun x y => adjusted b j (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have bs (x) : (s x).base.b = Reduction.bareDegree G x := (a x).bare
  have ts (x) : (s x).base.t = highBare G x := (a x).high
  have pair (x y) : adjusted b j (s x) (s y) = col j (s x) (s y) +
      addE b (Reduction.bareDegree G x) (highBare G x)
        (Reduction.bareDegree G y) (highBare G y) := by
    simp only [adjusted,arc,col,bs,ts]
    omega
  simp only [pair,keep_ADD,total_add] at bad
  have busy := sparse_rows f done h p b good none
  have debtPrice := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans he.ge (internal_le_debt f.free f.cap)) (Int.natCast_nonneg q)
  rw [Int.add_mul] at positive
  omega

end Erdos151.Order67.Master.Spend35.Sloped.Busy.Rounded
