import order67_lean.master.SlopeBill34
import order67_lean.master.Spend34

/-! Charge the slope comparison at its actual root. The signed amounts
at the far ends of bare edges use the same rows as the first deletion. -/
namespace Erdos151.Order67.Master.Spend34
open private vertex from order67_lean.master.Spend34
private abbrev base_vertex := @vertex
namespace Sloped
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private keep_ADD keep_MUL keep_NEG sum_neg from order67_lean.master.PurePrices
open private covers term_total from order67_lean.master.Spend34
variable {G : Host} {e w : Int}

def Bound (G : Host) : Prop :=
  ∀ x, high G x → 0 < Selection.r G x → ∀ u v a b : Int, v ≤ u → 0 ≤ v →
    supports (66-degree G x) u a → supports (66-degree G x) v b →
    2*(33-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(33-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(594-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)

private theorem keep_sub (P : Prop) (a b : Int) : keep P (a-b) = keep P a - keep P b := by
  by_cases h : P <;> simp [keep,h]

private theorem one_rate (part : Initial34.Partition G) (bound : Bound G)
    (eq : exc (J G) = e) (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (i : Rate) (ok : allowed (s x) i) :
    0 ≤ Sloped.vertex e w (s x) i + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (edge (s y) i)) := by
  obtain ⟨hi,lo,uv,nv,left,right⟩ := ok
  have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (atRow x).bare];exact hi
  have hits (y : V) : (s y).b-(s y).t = Selection.r G y := by
    rw [(atRow y).bare,(atRow y).high,Initial34.ht]
    have := Initial34.br part y
    omega
  have hit : 0 < Selection.r G x := by rw [← hits]; omega
  rw [(atRow x).deg] at left right
  have charge := bound x hx hit _ _ _ _ uv nv left right
  rw [eq] at charge
  have width := Int.mul_le_mul_of_nonneg_left ub nv
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (edge (s y) i)) =
      (i.price:Int) * (-(2*i.v*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) -
      2*(i.u-i.v)*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x) := by
    have ds (y : V) := (atRow y).deg
    have bs (y : V) := (atRow y).bare
    simp only [edge,hits,ds,keep_sub,keep_MUL,keep_NEG,total_sub,total_mul,sum_neg,
      neighbours,Selection.bareNet]
    simp only [bs]
  rw [mass]
  simp only [Sloped.vertex,hits,(atRow x).deg,← Int.mul_add]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [Int.mul_sub i.v,Int.mul_sub (i.u-i.v),← Int.mul_assoc i.v 2,← Int.mul_assoc (i.u-i.v) 2,
    Int.mul_comm i.v 2,Int.mul_comm (i.u-i.v) 2] at charge
  omega

private theorem all_rates (part : Initial34.Partition G) (bound : Bound G)
    (eq : exc (J G) = e) (ub : Selection.width G ≤ w)
    (s : V → Row) (atRow : ∀ x, At G x (s x)) (x : V) (rates : List Rate)
    (ok : ∀ i ∈ rates, allowed (s x) i) :
    0 ≤ (rates.map (Sloped.vertex e w (s x))).sum + Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (rates.map (edge (s y))).sum) := by
  induction rates with
  | nil => simp [keep,total_zero]
  | cons i is ih =>
    have more := ih (fun j h => ok _ (List.mem_cons_of_mem _ h))
    have first := one_rate part bound eq ub s atRow x i (ok _ (by simp))
    simp only [List.map_cons,List.sum_cons,keep_ADD,total_add]
    omega

theorem exclude (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RootBound G false) (slope : Bound G)
    (eq : exc (J G) = e) {lo : Int} (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ w)
    (ok : Accepts e lo w) : False := by
  obtain ⟨P,cells,hp⟩ := ok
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
    have list : (cells.map Cell.base).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := cells.map Cell.base}) f stop p part list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let r := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsCell x)).2
  have priced (x : V) : term P (r x) ≤ Exterior41.total (fun y =>
      keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
    have good := one _ (mem x)
    simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    let m := ((s x).rates.map (Sloped.vertex e w (r x))).sum
    have base := @base_vertex G false (shift P m) w f done part h p pr root ub r a x good.2
    have extra := all_rates part slope eq ub r a x (s x).rates good.1
    have adj : term (shift P m) (r x) = term P (r x) + m := by
      simp only [term,shift]
      split <;> omega
    rw [adj] at base
    simp only [cost,keep_ADD,total_add]
    unfold m r at *
    omega
  have total := Exterior41.total_le priced
  rw [term_total f h p part P r a,eq] at total
  have bad := antisymm_total (G := G) (fun x y => cost (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have := Int.mul_le_mul_of_nonneg_left lb (Int.natCast_nonneg P.w)
  omega

end Sloped
end Erdos151.Order67.Master.Spend34
