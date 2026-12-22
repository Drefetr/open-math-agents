import order67_lean.master.Wide37Bound
import order67_lean.master.Wide37Book
import order67_lean.master.Wide37Busy

/-! Sum the second-deletion prices. The mixed neighbour correction
counts only actual bare neighbours of a pure root. -/
namespace Erdos151.Order67.Master.Wide37
open Five36 (Prices Row At)
open Five36.Sloped (Cell Rate shift)
open Small35 (low)
open Reduction Exterior41 LowerPrices Lower33
open PurePrices (antisymm_total)
open scoped Classical
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open Wide36 (tags tilt allowed edge core mixed)
open Spend36.Sloped.Busy (CapDoubles)
variable {G : Host} {w z : Int} {ia m r cap : Nat}

private theorem keep_sub (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]


private theorem hit_count (G : Host) (x : V) (c : Int) :
    Exterior41.total (fun y => keep (Reduction.Bare G x y)
      (if 6 ≤ Reduction.bareDegree G y ∧ degree G y ≠ Reduction.bareDegree G y then c else 0)) =
      (hits G x:Int)*c := by
  unfold hits into
  rw [← total_keep]
  apply total_congr
  intro y
  change keep _ _ = keep (mixed G y ∧ Reduction.Bare G x y) _
  unfold keep mixed high core
  split <;> split <;> simp_all

private theorem one_rate (done : Complete G) (l : Lower) (f : Facts G) (p : Data G ia m z)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V)
    (able : degree G x = Reduction.bareDegree G x → r < low G x → Colourable (inherited G (highExterior G x))) (i : Rate) (ok : allowed r (s x) i) :
    0 ≤ vertex m z w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,pure,lo,uv,nv,left,right⟩ := ok
  have hitsEq (y : V) : (s y).b-(s y).t = low G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    rfl
  have hit : r < low G x := by rw [← hitsEq]; omega
  rw [(atRow x).deg] at left right
  rw [(atRow x).deg,(atRow x).bare] at pure
  have charge := slope l f done p x pure (able pure hit) _ _ _ _ uv nv left right
  have width := Int.mul_le_mul_of_nonneg_left ub nv
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (edge (s y) i)) =
      (i.price:Int) * (-(2*i.v*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) -
      2*(i.u-i.v)*neighbours (Selection.bareNet G)
        (debit G) x + (hits G x:Int) * (2*(i.a-i.b))) := by
    have ds (y : V) := (atRow y).deg
    have bs (y : V) := (atRow y).bare
    simp only [edge,hitsEq,ds,keep_ADD,keep_sub,keep_MUL,keep_NEG,total_sub,total_mul,total_add,sum_neg,
      neighbours,Selection.bareNet]
    simp only [bs,hit_count,debit,keep_ADD,total_add]
  rw [mass]
  simp only [vertex,hitsEq,(atRow x).deg,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,← Int.mul_assoc (i.u-i.v) 2,
    Int.mul_comm i.v 2,Int.mul_comm (i.u-i.v) 2] at charge
  omega

private theorem all_rates (done : Complete G) (l : Lower) (f : Facts G) (p : Data G ia m z)
    (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V)
    (able : degree G x = Reduction.bareDegree G x → r < low G x → Colourable (inherited G (highExterior G x))) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed r (s x) i) :
    0 ≤ (rates.map (vertex m z w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate done l f p ub s atRow x able i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega


private theorem priced (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G ia m z) (pr : PureRows G) (bound : CapDoubles G cap)
    (s : V → Cell) (a : ∀ x, At G x (s x).base) (x : V)
    {b : Nat → Int → Nat} {P : Prices}
    (able : degree G x = Reduction.bareDegree G x → r < low G x → Colourable (inherited G (highExterior G x)))
    (good : checkOne r m z cap b P (Selection.width G) (s x) = true) :
    term P (s x).base ≤ Exterior41.total (fun y => keep (Reduction.Bare G x y) (cost b (s x) (s y))) := by
  simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  let c := fun y => (s y).base
  let add := ((s x).rates.map (vertex m z (Selection.width G) (c x))).sum
  have base := vertex_bound (P := shift P add) f done stop p pr l (Int.le_refl _) c a x able good.2
  have extra := all_rates done l f p (Int.le_refl _) c a x able (s x).rates good.1
  have busyPay := contacts f stop p.hi bound b c a x
  have adj : term (shift P add) (c x) = term P (c x) + add := by
    simp only [term,Five36.Sloped.shift]
    split <;> (try split) <;> omega
  rw [adj] at base
  simp only [cost,Wide36.cost,keep_ADD,total_add]
  unfold add c at *
  omega

def weak (G : Host) (x : V) : Prop :=
  2 ≤ low G x ∧ ¬ Colourable (inherited G (highExterior G x))

theorem contradiction (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Data G ia m z) (pr : PureRows G) (bound : CapDoubles G cap)
    (few : (count (weak G):Int) ≤ quota ia) (range : ia ≤ 2)
    {lo hi : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ hi)
    (ok : Book ia m z cap lo hi) : False := by
  obtain ⟨P₀,b,k,fee,reg,ext,vc,hp⟩ := ok
  simp only [rowsOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at vc
  obtain ⟨⟨⟨⟨⟨⟨⟨lp,up⟩,dom⟩,extDom⟩,left⟩,right⟩,leftExt⟩,rightExt⟩ := vc
  let P := tilt P₀ k (Selection.width G)
  have positive : quota ia * fee < pos m z P₀ k (Selection.width G) := by
    have line (x) : pos m z P₀ k x = pos m z P₀ k 0 + ((37-(m:Int))*k+(P₀.w:Int))*x := by
      simp only [pos,Int.mul_zero,Int.add_mul,←Int.mul_assoc,Int.mul_add]
      omega
    rw [line] at lp up ⊢
    let c := (37-(m:Int))*k+(P₀.w:Int)
    by_cases neg : 0 ≤ c
    · have := Int.mul_le_mul_of_nonneg_left lb neg
      unfold c at *
      omega
    have := Int.mul_le_mul_of_nonneg_left ub (show 0 ≤ -c by omega)
    rw [Int.neg_mul,Int.neg_mul] at this
    unfold c at *
    omega
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq] at hp
  let special (x) := weak G x ∧ degree G x = Reduction.bareDegree G x ∧ high G x
  have existsCell (x : V) : ∃ s ∈ reg ++ ext, At G x s.base ∧
      (if special x then s ∈ ext else s ∈ reg) := by
    have list : (reg.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers f stop done p list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    by_cases h : special x
    · have heq : low G x = 2 := by
        have t : low G x ≤ ia := Nat.le_of_not_gt (fun hit => h.1.2 (admissible f p hit))
        have := h.1.1
        omega
      have tag : s.base.tag ∈ secondary := by
        simp only [secondary,List.mem_filter,decide_eq_true_eq]
        refine ⟨dom ▸ List.mem_map.mpr ⟨s,inS,rfl⟩,?_⟩
        simp only [Row.tag,atRow.bare,atRow.high,atRow.deg]
        refine ⟨h.2.2,h.2.1.symm,?_⟩
        rw [Initial34.ht]
        unfold low at heq
        omega
      rw [← extDom] at tag
      obtain ⟨t,mem,eq⟩ := List.mem_map.mp tag
      simp only [Row.tag,Prod.mk.injEq] at eq
      refine ⟨t,List.mem_append.mpr (.inr mem),⟨eq.1.trans atRow.bare,eq.2.1.trans atRow.high,
        eq.2.2.trans atRow.deg⟩,?_⟩
      rwa [if_pos h]
    exact ⟨s,List.mem_append.mpr (.inl inS),atRow,by rwa [if_neg h]⟩
  let s := fun x => Classical.choose (existsCell x)
  let c := fun x => (s x).base
  have mem (x) : s x ∈ reg ++ ext := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (c x) := (Classical.choose_spec (existsCell x)).2.1
  have pay (x : V) : term P (c x) - keep (special x) fee ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (cost b (s x) (s y))) := by
    have slot : if special x then s x ∈ ext else s x ∈ reg :=
      (Classical.choose_spec (existsCell x)).2.2
    by_cases h : special x
    · rw [if_pos h] at slot
      have able : degree G x = Reduction.bareDegree G x → 2 < low G x → Colourable (inherited G (highExterior G x)) :=
        fun _ e => admissible f p (by omega)
      have one := line_check (P := shift P₀ (-(fee:Int))) (s := s x) (k := k)
        lb ub (leftExt _ slot) (rightExt _ slot)
      have costed := priced l f stop done p pr bound s a x able one
      rw [keep,if_pos h]
      apply Int.le_trans _ costed
      simp only [term,P,c,tilt,Five36.Sloped.shift]
      split <;> (try split) <;> omega
    rw [if_neg h] at slot
    rw [keep,if_neg h,Int.sub_zero]
    have one := line_check (P := P₀) (s := s x) (k := k) lb ub (left _ slot) (right _ slot)
    have able : degree G x = Reduction.bareDegree G x → 1 < low G x →
        Colourable (inherited G (highExterior G x)) := by
      intro pure hit
      apply Classical.byContradiction
      intro bad
      have highX : high G x := by
        apply Classical.byContradiction
        intro no
        exact Wide36.positive f.free f.cap done x no pure
      exact h ⟨⟨hit,bad⟩,pure,highX⟩
    exact priced l f stop done p pr bound s a x able one
  have total := Exterior41.total_le pay
  rw [total_sub,total_keep] at total
  have := term_total p P c a
  have bad := antisymm_total (G := G) (fun x y => cost b (s x) (s y))
    (fun x y => hp _ (mem x) _ (mem y))
  have cover : count special ≤ count (weak G) := count_mono fun _ t => t.1
  have payFee := Int.mul_le_mul_of_nonneg_right
    (show (count special:Int) ≤ quota ia by omega) (Int.natCast_nonneg fee)
  have pos : quota ia * fee < 30*P.a + (37-(m:Int))*P.h + (m:Int)*P.mx +
      (P.m:Int)*z + (P.w:Int)*Selection.width G := positive
  omega

end Erdos151.Order67.Master.Wide37
