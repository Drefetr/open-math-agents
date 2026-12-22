import order67_lean.master.SparseMore35
import order67_lean.master.BusyRows35
import order67_lean.master.BusyTriangle35

/-! Use the sparse-triangle hypothesis only in the local occupancy sum. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private rate_mono from order67_lean.master.BusyRows35
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total from order67_lean.master.SlopeUse35
open private priced from order67_lean.master.BusyCheck35
variable {G : Host} {x : V} {n : Nat} {w : Int}

theorem sparse_price (f : Facts G) (done : Complete G) (p : Exterior G)
    (b : Book) (ok : SparseGood n b) (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → n + count (double35 G v) ≤ 8) (hx : Reduction.bareDegree G x = 12) :
    (b.fee (highBare G x) : Int) *
      (2*((highBare G x:Int)+count (double35 G x)+2*noContact G x)) ≤
      b.cap (highBare G x) + Exterior41.total (demand G b x) := by
  let z := noContact G x
  let k := count (double35 G x)
  have hz : z ≤ 3 := Pure.zero12 f.free f.cap hx
  have hk : k ≤ highBare G x := count_mono fun _ e => ⟨e.1,e.2.1⟩
  have ht := highBare_le G x
  have use (v : V) (hv : Pure.zeros G x v) :
      highBare G v + k + z + (if z = 3 then 1 else 0) ≤ 13 :=
    busy_point35 f done p hx v hv
  have possible : k + z + (if z = 3 then 1 else 0) ≤ 13 := by
    by_cases haveV : ∃ v, Pure.zeros G x v
    · obtain ⟨v,hv⟩ := haveV
      have := use v hv
      omega
    have ne : z = 0 := count_empty fun v h => haveV ⟨v,h⟩
    rw [ne]; simp; omega
  have rate_bound : (z : Int)*rate b (cutoff k z) ≤ Exterior41.total (demand G b x) := by
    change (count (Pure.zeros G x) : Int)*_ ≤ _
    rw [← total_keep]
    apply Exterior41.total_le
    intro v
    by_cases hv : Pure.zeros G x v
    · have := use v hv
      simp only [demand,keep,hx,hv,if_true,and_self]
      exact rate_mono b (by unfold cutoff; omega)
    simp [demand,keep,hv]
  have test := List.all_eq_true.mp ok (highBare G x) (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp test k (List.mem_range.mpr (by omega))
  have price := of_decide_eq_true (List.all_eq_true.mp row z (List.mem_range.mpr (by omega)))
  exact Int.le_trans (price possible (none x hx)) (Int.add_le_add_left rate_bound _)

private theorem sparse_measured (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 35)
    (p : Exterior G) (b : Book) (ok : SparseGood n b) (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → n + count (double35 G v) ≤ 8) (x : V) :
    room G b x - Exterior41.total (demand G b x) ≤
      addV b (Reduction.bareDegree G x) (highBare G x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y))) := by
  by_cases hx : Reduction.bareDegree G x = 12
  · have mass := Int.mul_le_mul_of_nonneg_left (low_bill f p h hx)
      (Int.natCast_nonneg (b.fee (highBare G x)))
    rw [Int.mul_add (↑(b.fee (highBare G x)) : Int) (Exterior41.total _)] at mass
    have price := sparse_price f done p b ok none hx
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
    have off : ¬ Reduction.bareDegree G x < 6 := by omega
    have r0 : room G b x = 0 := by simp [room,keep,off]
    rw [r0,addV,if_pos hx]
    omega
  have none : Exterior41.total (demand G b x) = 0 := by
    unfold demand
    simp [keep,hx]
  rw [none]
  by_cases low : Reduction.bareDegree G x < 6 <;> simp [room,keep,addV,addE,hx,low]

theorem sparse_rows (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 35)
    (p : Exterior G) (b : Book) (ok : SparseGood n b) (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → n + count (double35 G v) ≤ 8) :
    0 ≤ Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))) := by
  have total := Exterior41.total_le (sparse_measured f done h p b ok none)
  rw [total_sub,total_add,transpose (demand G b)] at total
  exact Int.le_trans (Int.sub_nonneg_of_le (Exterior41.total_le (rate_room f done h p b))) total

theorem assess
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = w) {b : Book} {P : Prices}
    {cells : List Cell} {q : Nat} {g margin : Int}
    (busy : margin ≤ Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) +
      Exterior41.total (fun x => Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (addE b (Reduction.bareDegree G x) (highBare G x)
          (Reduction.bareDegree G y) (highBare G y)))))
    (hp : priceChecks b P cells q g w margin = true) : False := by
  simp only [priceChecks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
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
    g*Selection.width G + Exterior41.total (fun x => addV b (Reduction.bareDegree G x) (highBare G x)) ≤ _ at total
  rw [hw] at total
  have bad := antisymm_total (G := G) (fun x y => arc b (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have bs (x) : (s x).base.b = Reduction.bareDegree G x := (a x).bare
  have ts (x) : (s x).base.t = highBare G x := (a x).high
  simp only [arc,bs,ts,keep_ADD,total_add] at bad
  have debtPrice := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans he.ge (internal_le_debt f.free f.cap)) (Int.natCast_nonneg q)
  rw [Int.add_mul] at positive
  omega

theorem sparse_exclude (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → n + count (double35 G v) ≤ 8)
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = w) (ok : SparseAccepts n w) : False := by
  obtain ⟨b,P,cells,q,g,good,hp⟩ := ok
  apply assess f stop done h p pr root slope he hw (P := P) (cells := cells) (q := q) (g := g)
    (sparse_rows f done h p b good none)
  simpa only [priceChecks,valid,Int.add_zero] using hp

theorem sparse_extra (none : ∀ v, Reduction.bareDegree G v = 12 → noContact G v = 3 → 1 + count (double35 G v) ≤ 8) (tri : busyTri35 G 2)
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = 22) (hw : Selection.width G = w) (ok : ExtraAccepts w) : False := by
  obtain ⟨b,j,P,cells,q,g,ok,hp⟩ := ok
  apply assess f stop done h p pr root slope he hw _ hp
  have bound := sparse_rows f done h p b ok none
  have sz : 3 ≤ count (sparse35 G 2) := by
    obtain ⟨a,d,c,t,ha,hd,hc⟩ := tri
    have l : count (fun z => z = c) < count (fun z => z = d ∨ z = c) :=
      count_lt (fun _ x => Or.inr x) (v := d) (.inl rfl) (fun e => G.loopless _ (e ▸ t.2.1))
    rw [count_singleton] at l
    have u : count (fun z => z = d ∨ z = c) < count (sparse35 G 2) := by
      refine count_lt ?_ ha ?_
      · rintro _ (rfl|rfl)
        · exact hd
        exact hc
      rintro (rfl|rfl)
      · exact G.loopless _ t.1
      exact G.loopless _ t.2.2
    omega
  have point (x : V) :
      addV b (Reduction.bareDegree G x) (highBare G x) + keep (sparse35 G 2 x) (35*(j:Int)) ≤
        addV (raise b j) (Reduction.bareDegree G x) (highBare G x) := by
    by_cases small : Reduction.bareDegree G x < 6
    · have ne : Reduction.bareDegree G x ≠ 12 := by omega
      by_cases t : highBare G x ≤ 2 <;> by_cases a : active G x <;>
        simp [addV,raise,rate,ne,small,sparse35,t,a,keep]
      all_goals omega
    have na : ¬ active G x := fun a => (by have := WitnessCore.active_low f.free f.cap a; omega)
    simp [addV,raise,small,sparse35,na,keep]
  have sum := Exterior41.total_le point
  rw [total_add,total_keep] at sum
  have more := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz)
    (show 0 ≤ 35*(j:Int) by omega)
  simp only [addE,raise] at bound ⊢
  unfold raise at sum
  omega

end Erdos151.Order67.Master.Spend35.Sloped.Busy
