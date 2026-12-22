import order67_lean.master.SparseRows35
import order67_lean.master.TripleBill35
import order67_lean.master.BusyRows35
import order67_lean.master.BusyTriangle35

/-! Evaluate a pair of low-contact vertices or the refined incidence charges. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total from order67_lean.master.SlopeUse35
open private priced from order67_lean.master.BusyCheck35
variable {G : Host} {x : V} {n : Nat} {w : Int}

theorem allAssess
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = 1378) {b : Book} {c : Nat → Nat} {P : Prices}
    {cells : List Cell} {q : Nat} {g margin : Int}
    (busy : margin ≤ Exterior41.total (fun x => addV (extraBook b c) (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (allE b c (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))))
    (hp : allChecks b c P cells q g margin = true) : False := by
  simp only [allChecks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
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
  change 32*P.a + 35*P.h + P.m*(256+22) + (P.w:Int)*Selection.width G + (q:Int)*debt G +
    g*Selection.width G + Exterior41.total (fun x => addV (extraBook b c) (Reduction.bareDegree G x) (highBare G x)) ≤ _ at total
  rw [hw] at total
  have bad := antisymm_total (G := G) (fun x y => allArc b c (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have bs (x) : (s x).base.b = Reduction.bareDegree G x := (a x).bare
  have ts (x) : (s x).base.t = highBare G x := (a x).high
  simp only [allArc,bs,ts,keep_ADD,total_add] at bad
  have debtPrice := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans he.ge (internal_le_debt f.free f.cap)) (Int.natCast_nonneg q)
  rw [Int.add_mul] at positive
  omega

theorem pair_exclude (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8) (sz : 2 ≤ count (sparse35 G 1))
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = 1378) (ok : PairPrice) : False := by
  obtain ⟨b,j,P,cells,q,g,ok,hp⟩ := ok
  apply assess f stop done h p pr root slope he hw _ hp
  have bound := sparse_rows f done h p b ok none
  have point (x : V) :
      addV b (Reduction.bareDegree G x) (highBare G x) + keep (sparse35 G 1 x) (35*(j:Int)) ≤
        addV (pairBook b j) (Reduction.bareDegree G x) (highBare G x) := by
    by_cases small : Reduction.bareDegree G x < 6
    · have ne : Reduction.bareDegree G x ≠ 12 := by omega
      by_cases t : highBare G x ≤ 1 <;> by_cases a : active G x <;>
        simp [addV,pairBook,rate,ne,small,sparse35,t,a,keep]
      all_goals omega
    have na : ¬ active G x := fun a => (by have := WitnessCore.active_low f.free f.cap a; omega)
    simp [addV,pairBook,small,sparse35,na,keep]
  have sum := Exterior41.total_le point
  rw [total_add,total_keep] at sum
  have more := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz)
    (show 0 ≤ 35*(j:Int) by omega)
  simp only [addE,pairBook] at bound ⊢
  unfold pairBook at sum
  omega

end Erdos151.Order67.Master.Spend35.Sloped.Busy
