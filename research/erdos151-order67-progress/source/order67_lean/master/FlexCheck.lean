import order67_lean.master.FlexPairs

/-! A positive initial balance is impossible. Vertex prices are bounded
by charges on directed bare edges whose two orientations sum to at most zero. -/
namespace Erdos151.Order67.Master.Spend34.Sloped.Flex
open Reduction Exterior41 LowerPrices Lower33 PurePrices
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total from order67_lean.master.Spend34
open private affine mass from order67_lean.master.FlexPairs
variable {G : Host} {e w l u g m : Int} {q z : Nat} {P : Prices}

private theorem priced (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RowBound G) (slope : SlopeBound G) (eq : exc (J G) = e)
    (eqw : Selection.width G = w) (upper : rho G ≤ u)
    (s : V → Line) (a : ∀ x, At G x (s x).cell.base) (x : V)
    (b : lo (s x).cell.base ≤ k G x ∧ k G x ≤ hi (s x).cell.base)
    (ok : check P q m z g e w u (s x) = true) :
    2*(term P (s x).cell.base + extra (s x).cell.base q z g + m*k G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (bill (s x) (s y) (k G x) (k G y))) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rt,cl⟩,pri⟩,rates⟩,bound⟩ := ok
  have base := row_total f done part h p pr root eqw upper (fun y => (s y).cell.base) a x rt cl pri
  have charge := rates_total part slope eq eqw upper (fun y => (s y).cell.base) a x (s x).cell.rates rates
  have limit := affine b (coeff (s x) m)
  rw [coeff,Int.mul_assoc,Int.add_mul] at limit
  rw [coeff] at bound
  rw [mass s a x]
  simp only [cost,keep_ADD,total_add]
  simp only [boost,Int.add_mul] at bound ⊢
  rw [Int.mul_sub] at base charge
  omega

private theorem extra_total (part : Initial34.Partition G)
    (s : V → Row) (a : ∀ x, At G x (s x)) (q z : Nat) (g : Int) :
    Exterior41.total (fun x => extra (s x) q z g) =
      g*Selection.width G + ((q:Int)*debt G - (z:Int)*
        Exterior41.total (fun x => keep (active G x) (strictCost (degree (marked G) x)))) := by
  have adj (x : V) : extra (s x) q z g =
      g*((degree G x:Int)+Reduction.bareDegree G x) +
        ((q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) -
        (z:Int)*keep (active G x) (strictCost (degree (marked G) x))) := by
    have j : (degree G x:Int) - Reduction.bareDegree G x = degree (marked G) x := by
      have := degree_split G x
      omega
    simp only [extra,(a x).deg,(a x).bare,j]
    by_cases y : high G x
    · have off := (part x).mpr y
      change 6 ≤ Reduction.bareDegree G x at y
      simp [y,keep,off]
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    simp [y,keep,on]
  rw [total_congr adj,total_add,total_sub,total_mul,total_mul,total_mul,← debt_eq]
  rfl

private theorem intercept {a x b : Int} (h : a ≤ x) (i : x ≤ b) (r : Int) :
    min (r*a) (r*b) ≤ r*x := by
  by_cases hr : 0 ≤ r
  · have := Int.mul_le_mul_of_nonneg_left h hr
    omega
  have := Int.mul_le_mul_of_nonneg_left i (show 0 ≤ -r by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

theorem exclude (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 34) (p : Exterior G) (pr : PureRows G)
    (root : RowBound G) (slope : SlopeBound G)
    (localK : ∀ x, active G x → let j : Int := degree (marked G) x
      let L := linkEdges (marked G) x
      max j 10 ≤ L ∧ L ≤ (j-1)*(j-1)/4 + 1)
    (sumK : Exterior41.total (k G) = (264+exc (J G))/2 + 3*rho G)
    (strict : Exterior41.total (fun x => keep (active G x) (strictCost (degree (marked G) x))) ≤
      (if exc (J G) = 18 then 2352 else 6400) - 312*rho G)
    (eq : exc (J G) = e) (eqw : Selection.width G = w)
    (lower : l ≤ rho G) (upper : rho G ≤ u) (ok : Accepts e w l u) : False := by
  obtain ⟨P,lines,q,m,z,g,hp⟩ := ok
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
  have existsLine (x : V) : ∃ s ∈ lines, At G x s.cell.base := by
    have list : (lines.map (fun s => s.cell.base)).map Row.tag = tags := by
      rw [List.map_map]
      exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := lines.map (fun s => s.cell.base)})
      f stop p part list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsLine x)
  let r := fun x => (s x).cell.base
  have mem (x) : s x ∈ lines := (Classical.choose_spec (existsLine x)).1
  have a (x) : At G x (s x).cell.base := (Classical.choose_spec (existsLine x)).2
  have b (x) := bounds part p localK x (a x)
  have charge := Exterior41.total_le
    (fun x => priced f done part h p pr root slope eq eqw upper s a x (b x) (one _ (mem x)))
  rw [total_mul,total_add,total_add,total_mul,extra_total part r a q z g,term_total f h p part P r a,
      sumK,eq,eqw] at charge
  have bad := antisymm_total (G := G) (fun x y => bill (s x) (s y) (k G x) (k G y))
    (fun x y => pair (b x) (b y) (pairs _ (mem x) _ (mem y)))
  have mark := intercept (a := (264+e)/2+3*l) (b := (264+e)/2+3*u)
    (x := (264+e)/2+3*rho G) (by omega) (by omega) m
  have debtLower := internal_le_debt f.free f.cap
  rw [eq] at debtLower strict
  have debtPrice := Int.mul_le_mul_of_nonneg_left debtLower (Int.natCast_nonneg q)
  have slack := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans strict (show _ ≤ (if e = 18 then 2352 else 6400) - 312*l by omega))
    (Int.natCast_nonneg z)
  omega

end Erdos151.Order67.Master.Spend34.Sloped.Flex
