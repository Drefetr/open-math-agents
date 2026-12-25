import GeneralCap14BandGraph
import OrderCap14CoreBandNumerics

/-! The cap-14 band with core comparison floors and a scalar contact budget. -/
namespace Erdos151.GeneralLower.PaidDeletion

open scoped Classical
open Erdos151.Order67 Erdos151.Order67.Reduction Erdos151.GeneralContactEstimates

namespace CoreBand

open Order85Numerics.Cap14Band (Prices Potential depth bound contact debtMax rootBase rootDepth cost upper)
open Order85Numerics.Cap14CoreBand
open Band (debt_max debt_max_le band_min_terminal gapLimit lookup lookup_bounds)

def ScalarContact {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  28*(∑ v : Fin n, graphPureExcess G (active G) v)+
    18*graphDebt G (active G) ≤ (contact n : Int)

/-- The established graph contact inequality supplies the scalar input. -/
theorem scalarContact_of_sources {n : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Links G r} (lo : 85 ≤ n) (cap14 : safeSetCap n = 14) (h4 : G.CliqueFree 4)
    (done : Complete G) (ret : Retained L) (src : ContactSources n G r) : ScalarContact G := by
  have inequality := contact_inputs_inequality (show 67 ≤ n by omega) h4 done ret src
  change _+(contactCoeffD n : Int)*graphDebt G (active G) ≤ _ at inequality
  have sub : n-28+1 = n-27 := by omega
  simpa [ScalarContact,contactCoeffX,contactCoeffD,contactRhs,cap14,contact,sub] using inequality

private def extension : List (Nat × Nat × Nat) :=
  [(337,7,267),(351,7,279),(366,8,282),(382,7,306),(398,8,309),
    (414,10,300),(430,9,325),(447,9,339),(464,11,329)]

private def core12Floor (m : Nat) : Nat :=
  ComparisonFloors.val ComparisonFloors.core12 (min m 67)

private theorem core12_valid {n : Nat} (m : Nat) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 12 m (core12Floor m) :=
  comparisonEdgeFloor_lift_order (min_le_left m 67)
    (GeneralAllowance.ComparisonEdgeFloor.relabel
      (comparisonEdgeFloor_at_67 (ComparisonFloors.validCore12 (min m 67))) (min_le_right m 67))

def core13Floor (m : Nat) : Nat :=
  if m ≤ 67 then ComparisonFloors.val ComparisonFloors.core13 m
  else (extension.getD (min (m-68) 8) (0,0,0)).1

private def extensionCheck (i : Nat) : Bool :=
  let m := 68+i
  let row := extension.getD i (0,0,0)
  decide (0 < (m : Int)-2*row.2.1 ∧
    ((m : Int)-2*row.2.1)*((row.1 : Int)-1) < (m : Int)*row.2.2) &&
  (List.range 14).all fun d => decide
    ((row.2.1 : Int)*d+row.2.2 ≤ (d : Int)*d+core12Floor (m-d-1))

private theorem extension_checked :
    (List.range 9).all extensionCheck = true := by decide +kernel

/-- Cap-13 comparison floor with no supplied comparison certificates. -/
theorem core13Floor_valid {n : Nat} (m : Nat) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 13 m (core13Floor m) := by
  by_cases small : m ≤ 67
  · simpa only [core13Floor, if_pos small] using
      GeneralAllowance.ComparisonEdgeFloor.relabel
        (comparisonEdgeFloor_at_67 (ComparisonFloors.validCore13 m)) small
  · let i := min (m-68) 8
    have cover : 68+i ≤ m := by dsimp [i]; omega
    unfold core13Floor
    rw [if_neg small]
    apply comparisonEdgeFloor_lift_order (t := 68+i) cover
    have checks := List.all_eq_true.mp extension_checked i
      (List.mem_range.mpr (by dsimp [i]; omega))
    obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp checks
    have arithmetic := of_decide_eq_true arith
    let row := extension.getD i (0,0,0)
    apply comparisonEdgeFloor_supportingLine (slope := (row.2.1 : Int))
      (intercept := (row.2.2 : Int)) (b := fun d => core12Floor (68+i-d-1))
    · intro d _ _
      exact core12_valid _
    · intro d hd _
      exact of_decide_eq_true (List.all_eq_true.mp lines d (List.mem_range.mpr (by omega)))
    · intro e he
      by_contra! bad
      have pos : (0 : Int) < ((68+i : Nat) : Int)-2*row.2.1 := arithmetic.1
      have strict : (((68+i : Nat) : Int)-2*row.2.1)*((row.1 : Int)-1) <
          ((68+i : Nat) : Int)*row.2.2 := arithmetic.2
      have mul := Int.mul_le_mul_of_nonneg_left
        (show (e : Int) ≤ (row.1 : Int)-1 by change e < row.1 at bad; omega) (le_of_lt pos)
      linarith only [strict,mul,he]

def baselineCheck (m : Nat) (r : Prices) : Bool :=
  decide (0 < (m : Int)-2*r.baselineSlope ∧
    ((m : Int)-2*r.baselineSlope)*((r.floor : Int)-1) < (m : Int)*r.baselineIntercept) &&
  (List.range 15).all fun d => decide
    (r.baselineSlope*d+r.baselineIntercept ≤ (d : Int)*d+core13Floor (m-d-1))

private theorem baseline_valid {n m : Nat} {r : Prices} (check : baselineCheck m r = true)
    :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 14 m r.floor := by
  obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp check
  have arithmetic := of_decide_eq_true arith
  apply comparisonEdgeFloor_supportingLine (slope := r.baselineSlope)
    (intercept := r.baselineIntercept) (b := fun d => core13Floor (m-d-1))
  · intro d _ _
    exact core13Floor_valid _
  · intro d hd _
    exact of_decide_eq_true (List.all_eq_true.mp lines d (List.mem_range.mpr (by omega)))
  · intro e he
    by_contra! bad
    have mul := Int.mul_le_mul_of_nonneg_left
      (show (e : Int) ≤ (r.floor : Int)-1 by omega) (le_of_lt arithmetic.1)
    linarith only [mul,arithmetic.2,he]

def linesCheck (m : Nat) (r : Prices) : Bool :=
  decide (r.slope ≤ r.inactiveSlope ∧
    4*(r.inactiveSlope-r.slope) ≤ (m : Int)-2*r.slope ∧
    0 ≤ 4*(r.inactiveIntercept-r.intercept)+40*(r.inactiveSlope-r.slope)) &&
  (List.range 15).all fun d => decide
    (r.slope*d+r.intercept ≤ (d : Int)*d+core13Floor (m-d-1) ∧
      r.inactiveSlope*d+r.inactiveIntercept ≤ (d : Int)*d+core13Floor (m-d-1))

inductive Slot (m : Nat) (r : Prices) where
  | ordinary (certificate : OrdinaryCertificate m r)
  | priced (active : Order85Numerics.Cap14CoreBand.priced m = true) (lines : linesCheck m r = true)
      (certificate : Certificate m r)

structure Datum (m : Nat) where
  prices : Prices
  baseline : baselineCheck m prices = true
  slot : Slot m prices

/-- The same terminal walk supplies the ordinary comparison budget
and, when needed, the strict priced comparison. -/
theorem terminal {n k m : Nat} {G : SimpleGraph (Fin n)} (lo : 85 ≤ n) (hi : n ≤ 97)
    (h4 : G.CliqueFree 4) (cap14 : safeSetCap n = 14)
    (cap : graphCap G (safeSetCap n)) (contactIneq : ScalarContact G)
    {P : Finset (Fin n)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (size : P.card = m) (mk : rootDepth n m = k) (mn : m < n)
    (blo : 18+8*(k : Int) ≤ b) (bhi : b ≤ graphDebt G (active G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    (possible : Order85Feasibility.feasible 27 18 k (graphDebt G (active G)-b).toNat
      (b-(18+8*(k : Int))).toNat n = true)
    (d : Datum m)
    (coupled : ∀ C : Certificate m d.prices, linesCheck m d.prices = true →
      lookup C.potential k (graphDebt G (active G)-b) ≤
        (d.prices.weight m : Int)*p-(d.prices.loss : Int)*inactiveBareLoss G P+
        (2*(d.prices.weight m : Int)-d.prices.loss+d.prices.rho)*(b-(18+8*(k : Int)))) :
    False := by
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin n, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase n+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  change 28*X+18*D ≤ (contact n : Int) at contactIneq
  have pureBound : X ≤ Order85Numerics.Cap14Band.pure n D := by
    unfold Order85Numerics.Cap14Band.pure
    exact (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => graphPureExcess_nonneg G (active G) v
  have eBound : E ≤ D := initial_energy_le_debt h4 cap
  have trim : 0 ≤ Ls := by
    have := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have wb : widthBase n = 20*(n : Int) := by norm_num [widthBase,capWidthCoeff,cap14]
  have normalized : W ≤ upper n D := by dsimp [W,upper]; rw [wb]; omega
  have floor := baseline_valid (n := n) d.baseline
  have edges (s : Bool) : (d.prices.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s cap)
  have lower := raw_terminal_width w good
  rw [raw_width_contact_eq] at lower
  have credit0 := (accounting w).2.2.1
  have left := edges false
  have right := edges true
  have floorPay : 4*(d.prices.floor : Int)+p ≤ W := by omega
  let g := (D-b).toNat
  let z := (b-(18+8*(k : Int))).toNat
  have ge : (g : Int) = D-b := Int.toNat_of_nonneg (by omega)
  have ze : (z : Int) = b-(18+8*(k : Int)) := Int.toNat_of_nonneg (by omega)
  have eqD : ((rootBase n m+g : Nat) : Int)+(z : Int) = D := by
    unfold rootBase
    rw [mk]
    push_cast
    omega
  have dmax := debt_max contactIneq x0
  have domain : rootBase n m+g+z ≤ debtMax n := by omega
  have eligible : cost n m d.prices g-2*(z : Int) ≤ upper n ((rootBase n m+g : Nat)+(z : Int)) := by
    unfold cost
    rw [mk,allowance_matches,eqD,ge,ze]
    change _ ≤ upper n D at normalized
    change 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ p at paid
    omega
  have live : Order85Feasibility.feasible 27 18 (rootDepth n m) g z n = true := by
    rw [mk]; exact possible
  cases d.slot with
  | ordinary C =>
    have reject := margin_of_scan (C.margins n lo hi mn) domain eligible live
    simpa only [C.unpriced, Bool.false_eq_true, if_false] using reject
  | priced paidMode checks C =>
    have strict := margin_of_scan (C.margins n lo hi mn) domain eligible live
    simp only [paidMode, if_true] at strict
    rw [eqD,mk,ze] at strict
    obtain ⟨arith,lineCheck⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨slope,lossLe,coeff⟩ := of_decide_eq_true arith
    have loss0 : 0 ≤ 4*(d.prices.inactiveSlope-d.prices.slope) := by omega
    have hw : (d.prices.weight m : Int) = (m : Int)-2*d.prices.slope :=
      Int.toNat_of_nonneg (loss0.trans lossLe)
    have hl : (d.prices.loss : Int) = 4*(d.prices.inactiveSlope-d.prices.slope) :=
      Int.toNat_of_nonneg loss0
    have lines (i : Nat) (id : i ≤ 14) :=
      of_decide_eq_true (List.all_eq_true.mp lineCheck i (List.mem_range.mpr (by omega)))
    obtain ⟨sides,width⟩ := raw_terminal_coupled_comparison_sides h4 cap cap14 w good
      size (fun i _ _ => core13Floor_valid _) slope
      (fun i id _ => (lines i id).1) (fun i id _ => (lines i id).2)
    have left := sides false
    have right := sides true
    have scaled := Int.mul_le_mul_of_nonneg_left width (loss0.trans lossLe)
    have comparison :
        4*((m : Int)*d.prices.intercept+(d.prices.inactiveIntercept-d.prices.intercept)*I)+
          4*(d.prices.inactiveSlope-d.prices.slope)*S+((m : Int)-2*d.prices.slope)*p ≤
          ((m : Int)-2*d.prices.slope)*W := by
      change _ ≤ ((m : Int)-2*d.prices.slope)*W at scaled
      linarith only [left,right,scaled]
    rw [← hw,← hl] at comparison
    have cross : M ≤ D-E := crossing_marks_le_initial_gap h4 cap
    have bare := inactive_bare_degree_bound G
    rw [cap14] at bare
    norm_num at bare
    have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
      dsimp [J,S,inactiveBareLoss]
      ring
    rw [← decomp] at bare
    change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
    have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
    have potential := coupled C checks
    change lookup C.potential k (D-b) ≤ (d.prices.weight m : Int)*p-(d.prices.loss : Int)*J+
      (2*(d.prices.weight m : Int)-d.prices.loss+d.prices.rho)*(b-(18+8*(k : Int))) at potential
    have adjust : lookup C.potential k (D-b)-(d.prices.rho : Int)*(b-(18+8*(k : Int))) ≤
      (d.prices.weight m : Int)*p-(d.prices.loss : Int)*J+
      (2*(d.prices.weight m : Int)-d.prices.loss)*(b-(18+8*(k : Int))) := by
      linarith only [potential]
    have necessary := coupled_relaxed_endpoint
      (show 0 ≤ (d.prices.loss : Int) by rw [hl]; exact loss0)
      (show (d.prices.loss : Int) ≤ d.prices.weight m by rw [hl,hw]; exact lossLe)
      eBound pureBound trim rfl comparison sb adjust
    rw [wb] at necessary
    have clip : (min 60000 (Order85Numerics.Cap14Band.value C.potential.rows k g) : Nat) ≤
        Order85Numerics.Cap14Band.value C.potential.rows k g := min_le_right _ _
    have liftClip : ((min 60000 (Order85Numerics.Cap14Band.value C.potential.rows k g) : Nat) : Int) ≤
        lookup C.potential k (D-b) := by
      change _ ≤ (Order85Numerics.Cap14Band.value C.potential.rows k g : Int)
      exact_mod_cast clip
    have inactiveMono := Int.mul_nonneg
      (show 0 ≤ 4*(d.prices.inactiveIntercept-d.prices.intercept)+10*(d.prices.loss : Int) by
        rw [hl]
        linarith only [coeff]) (show 0 ≤ I by dsimp [I]; omega)
    unfold upper at strict
    linarith only [necessary,strict,inactiveMono,liftClip]

theorem exclude {n : Nat} {G : SimpleGraph (Fin n)} (lo : 85 ≤ n) (hi : n ≤ 97)
    (h4 : G.CliqueFree 4) (cap14 : safeSetCap n = 14)
    (cap : graphCap G (safeSetCap n)) (contactIneq : ScalarContact G)
    (bad : ¬ Erdos151.General.Colourable G)
    (orderFloor : OrderFloor G 27)
    (excessFloor : ∀ Q, Witness G Q → (18 : Int) ≤ exc Q)
    (data : ∀ m, 51 ≤ m → m ≤ 96 → Nonempty (Datum m)) : False := by
  have localPrice : LocalDegreePrice G := by
    apply localDegreePrice_of_cap_floor h4 cap
    intro Q w
    have h := excessFloor Q w
    omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,_,blo,_,bhi,paid,possible,coupled⟩ :=
    leastSlack_priced_walk h4 cap cap14 (qFloor := 27) (β := 18)
      (by decide) orderFloor localPrice excessFloor
      (limit := 5) (Or.inr ⟨rfl, by decide⟩) bad
  let m := n-1-k
  have length := (accounting w.walk).1
  have size : P.card = m := by dsimp [m]; omega
  have mk : rootDepth n m = k := by unfold rootDepth m; omega
  have mn : m < n := by dsimp [m]; omega
  have dm := debt_max contactIneq
    (Finset.sum_nonneg fun v _ => graphPureExcess_nonneg G (active G) v)
  have mlo : 51 ≤ m := band_min_terminal lo hi (by omega)
  have mhi : m ≤ 96 := by omega
  let d := Classical.choice (data m mlo mhi)
  have count : supportSize G ≤ n := by have := inactiveVertices_card G; omega
  apply terminal lo hi h4 cap14 cap contactIneq w.walk good size mk mn blo bhi
    paid (possible n count) d
  intro C check
  have hs := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have loss0 : 0 ≤ (d.prices.loss : Int) := by omega
  have lossLe : (d.prices.loss : Int) ≤ d.prices.weight m := by
    unfold Prices.loss Prices.weight
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 4*(d.prices.inactiveSlope-d.prices.slope)),
      Int.toNat_of_nonneg (by omega : 0 ≤ (m : Int)-2*d.prices.slope)]
    exact hs.2.1
  have kd : k ≤ depth m := by unfold depth m; omega
  have maxDebt := debt_max_le hi
  have gap : graphDebt G (active G)-b ≤ gapLimit m k := by
    simp only [gapLimit,bound]
    omega
  have grow (j : Nat) (hj : j < depth m) : gapLimit m (j+1)+14 ≤ gapLimit m j := by
    simp only [gapLimit,bound]
    omega
  have rules := lookup_bounds C.potential
  exact coupled d.prices.rho loss0 lossLe (depth m) (gapLimit m) (lookup C.potential)
    (fun j => m+1+j) (fun j _ => by omega) grow
    (fun g s e c g0 gu s0 sb e0 c0 sum _ => by
      have pay : 28-2*min 5 (g/27) ≤ 40-4*s-2*e-2*c := by omega
      have scaled := Int.mul_le_mul_of_nonneg_left pay (loss0.trans lossLe)
      have saved := Int.mul_nonneg
        (show 0 ≤ 2*(d.prices.weight m : Int)-(d.prices.loss : Int) by omega) c0
      linarith only [rules.1 g g0 gu,scaled,saved])
    rules.2 kd (by dsimp [m]; omega) gap

end CoreBand

end Erdos151.GeneralLower.PaidDeletion
