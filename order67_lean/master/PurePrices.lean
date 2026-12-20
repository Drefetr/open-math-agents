import order67_lean.master.PureBill
import order67_lean.master.PurePricesSum
import order67_lean.master.FourLow

/-! From real bare incidences to the price inequalities. All rows refer
to the same actual graph. In particular each active neighbour contributes
its own degree to every high-root deletion in which it occurs. -/
namespace Erdos151.Order67.Master.PurePrices
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private ten_contacts from order67_lean.master.ContactBounds
variable {G : Host} {g : Bool} {x : V} {P : Prices} {u : Int}

/-- For roots missing the active set we may pay for one further live deletion. -/
def RootBound (G : Host) (g : Bool) : Prop :=
  ∀ v, high G v → fee g (degree G v) (Selection.r G v) +
    2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) v ≤
      Selection.width G

structure At (G : Host) (x : V) (s : Row) : Prop where
  bare : s.b = Reduction.bareDegree G x
  high : s.t = highBare G x
  deg : s.d = degree G x

private theorem covers (f : Facts G) (stop : NoSigning G) (p : Pure33 G)
    (part : Initial34.Partition G) (ok : P.rows.map Row.tag = tags) (x : V) :
    ∃ s ∈ P.rows, At G x s := by
  have top := degree_le f.free f.cap x
  have split := degree_split G x
  have t := highBare_le G x
  have line : (Reduction.bareDegree G x,highBare G x,degree G x) ∈ tags := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show Reduction.bareDegree G x < 14 by omega),
      List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show highBare G x < Reduction.bareDegree G x+1 by omega),?_⟩⟩
    by_cases low : Reduction.bareDegree G x ≤ 5
    · have a : active G x := Classical.byContradiction fun n =>
        Nat.not_le_of_gt ((part x).mp n) low
      have min := minJ f.free x a
      rw [p.exactMarks] at min
      rw [if_pos low]
      exact List.mem_map.mpr ⟨degree G x-Reduction.bareDegree G x-8,
        List.mem_range.mpr (by omega),by simp;omega⟩
    have off := (part x).mpr (show high G x from Nat.lt_of_not_ge low)
    have pure := p.pure x off
    have notbad : ¬ (Reduction.bareDegree G x = 13 ∧ highBare G x < 9) := by
      intro bad
      have := fourLow f.free f.cap stop x pure bad.1
      omega
    simp [low,notbad,pure]
  rw [← ok] at line
  obtain ⟨s,mem,h⟩ := List.mem_map.mp line
  simp only [Row.tag,Prod.mk.injEq] at h
  exact ⟨s,mem,h.1,h.2.1,h.2.2⟩

private theorem At.index {s : Row} (a : At G x s) (part : Initial34.Partition G) :
    s.index = key G x := by
  have eq : Reduction.bareDegree G x ≤ 5 ↔ active G x := by
    refine ⟨fun low => Classical.byContradiction fun n => Nat.not_le_of_gt ((part x).mp n) low,?_⟩
    intro a
    exact Nat.le_of_not_gt fun h => (part x).mpr h a
  simp only [Row.index,key,a.bare,a.high,a.deg,eq]

private theorem clip (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (p : Pure33 G) (pr : PureRows G) (x : V) (lo : 10 ≤ Reduction.bareDegree G x) :
    floor (Reduction.bareDegree G x) (highBare G x) ≤ privateContact G x := by
  have pure := p.pure _ ((part x).mpr (show high G x from by unfold high;omega))
  have top := degree_le f.free f.cap x
  unfold floor
  split
  · next h => exact (ten_contacts f.free f.cap done pure h).2
  have r := pr x pure (by omega)
  split
  · next h =>
      split
      · next h' => exact r.lift11 h (.inl h')
      exact r.floor11 h
  split
  · next h => exact r.floor12 h
  have d : Reduction.bareDegree G x = 13 := by omega
  have nn : 0 ≤ privateDeficit G x := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro w
    unfold keep;split <;> omega
  have base := r.base
  rw [d,r.zero13 d] at base
  omega

private theorem keep_ADD (P : Prop) (a b : Int) : keep P (a+b) = keep P a + keep P b := by
  by_cases h : P <;> simp [keep,h]

private theorem keep_MUL (P : Prop) (a b : Int) : keep P (a*b) = a * keep P b := by
  by_cases h : P <;> simp [keep,h]

private theorem keep_NEG (P : Prop) (a : Int) : keep P (-a) = -keep P a := by
  by_cases h : P <;> simp [keep,h]

private theorem sum_neg (f : V → Int) :
    Exterior41.total (fun y => -f y) = -Exterior41.total f := by
  simpa using total_mul (-1) f

private theorem vertex (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (hi : Reduction.highCount G = 33) (p : Pure33 G) (pr : PureRows G)
    (root : RootBound G g) (ub : Selection.width G ≤ u)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V) (ok : checkRow P g u (s x) = true) :
    term P (s x) ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨rt,cl⟩,pri⟩,bound⟩ := ok
  have nonroot : 0 ≤ ((s x).root : Int) *
      (u - fee g (s x).d ((s x).b-(s x).t) -
        2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) := by
    rcases rt with zero|big
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (a x).bare];exact big
    have hit : (s x).b-(s x).t = Selection.r G x := by
      rw [(a x).bare,(a x).high,Initial34.ht]
      have := Initial34.br part x
      omega
    rw [(a x).deg,hit]
    have := root x hx
    omega
  have nonclip : 0 ≤ ((s x).clip : Int) *
      (privateContact G x - floor (s x).b (s x).t) := by
    rcases cl with zero|⟨big,_⟩
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    rw [(a x).bare] at big ⊢
    rw [(a x).high]
    have := clip f done part p pr x big
    omega
  rw [(a x).index part] at pri
  have nonpriv := many_bound pr x (s x).priv pri
  rw [hi] at nonpriv
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  have ds (y : V) := (a y).deg
  have is (y : V) := (a y).index part
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) =
      -((highBare G x : Int) * (s x).highRate +
        ((Reduction.bareDegree G x : Int) - highBare G x) * (s x).lowRate) +
      ((s x).root : Int) * (-(2*neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) x)) +
      ((s x).clip : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2 * ((Reduction.bareDegree G y:Int) - highBare G y))) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (((s x).priv.map fun i => (i.price : Int)*privateB (key G x) (key G y) i).sum)) := by
    simp only [charge,bs,ts,ds,is,keep_ADD,keep_MUL,keep_NEG,total_add,total_mul,sum_neg,
      bare_total,neighbours,Selection.bareNet]
  rw [mass]
  unfold privateContact at nonclip
  rw [hi] at nonclip
  unfold value at bound
  simp only [bs,ts,ds,is,Int.mul_sub,Int.mul_add,Int.mul_neg] at bound nonroot nonclip ⊢
  omega

private theorem term_total (f : Facts G) (hi : Reduction.highCount G = 33) (p : Pure33 G)
    (part : Initial34.Partition G) (P : Prices) (s : V → Row) (a : ∀ x, At G x (s x)) :
    Exterior41.total (fun x => term P (s x)) =
      34*P.a + 33*P.h + P.m * (272+exc (J G)) + P.w * Selection.width G := by
  have h (x : V) : term P (s x) = keep (active G x) P.a + keep (high G x) P.h +
      P.m * (degree (marked G) x : Int) +
      P.w * ((degree G x:Int) + Reduction.bareDegree G x) := by
    have m : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
      have := degree_split G x
      omega
    unfold term
    rw [(a x).bare,(a x).deg,m]
    by_cases h : high G x
    · have off := (part x).mpr h
      change 6 ≤ Reduction.bareDegree G x at h
      simp [high,keep,h,off]
    have on := Classical.byContradiction fun n => h ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at h
    simp [high,keep,h,on]
  have total : twice (marked G) = 272 + exc (J G) := by
    have sup := orderJ f.free
    have sz := p.size
    unfold exc
    rw [sup,p.exactMarks,sz]
    omega
  have sz := p.size
  unfold supportSize at sz
  change count (high G) = 33 at hi
  rw [total_congr h,total_add,total_add,total_add,total_keep,total_keep,total_mul,total_mul,
    sum_degree,total,sz,hi]
  rfl

theorem exclude (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 33) (p : Pure33 G) (pr : PureRows G) (e : Int)
    (eq : exc (J G) = e) (g : Bool) (root : RootBound G g)
    {lo hi : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (ok : Accepts e g lo hi) : False := by
  obtain ⟨P,hp⟩ := ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨positive,dom⟩,one⟩,pairs⟩ := hp
  have part : Initial34.Partition G := by
    intro v
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G v
      rw [← p.pure v off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have existsRow := covers f stop p part dom
  let s := fun x => Classical.choose (existsRow x)
  have mem (x) : s x ∈ P.rows := (Classical.choose_spec (existsRow x)).1
  have a (x) : At G x (s x) := (Classical.choose_spec (existsRow x)).2
  have total := Exterior41.total_le
    (fun x => vertex f done part h p pr root ub s a x (one _ (mem x)))
  rw [term_total f h p part P s a,eq] at total
  have bad := antisymm_total (G := G) (fun x y => charge (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have := Int.mul_le_mul_of_nonneg_left lb (Int.natCast_nonneg P.w)
  omega

end Erdos151.Order67.Master.PurePrices
