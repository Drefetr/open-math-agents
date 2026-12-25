import GeneralHypothesisEquivalence67
import OrderCap14BandNumerics

/-! Graph adapter for the shared terminal-order cap-14 certificate. -/
namespace Erdos151.GeneralLower.PaidDeletion

open scoped Classical
open Erdos151.Order67
open Erdos151.Order67.Reduction
open Erdos151.GeneralContactEstimates


namespace Band

open Order85Numerics.Cap14Band

private def gapLimit (m j : Nat) : Int := bound m j

private theorem contact_bound {n : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Links G r} (lo : 85 ≤ n) (cap14 : safeSetCap n = 14)
    (facts : Facts G (defaultParams n)) (done : Complete G) (ret : Retained L)
    (src : ContactSources n G r) :
    28*(∑ v : Fin n, graphPureExcess G (active G) v)+
      18*graphDebt G (active G) ≤ (contact n : Int) := by
  have contactIneq := contact_inputs_inequality (show 67 ≤ n by omega) facts.free done ret src
  change _+(contactCoeffD n : Int)*graphDebt G (active G) ≤ _ at contactIneq
  have sub : n-28+1 = n-27 := by omega
  simpa [contactCoeffX,contactCoeffD,contactRhs,cap14,contact,sub] using contactIneq

private theorem debt_max {n : Nat} {D X : Int}
    (contactIneq : 28*X+18*D ≤ (contact n : Int)) (xn : 0 ≤ X) :
    D ≤ (debtMax n : Int) := by
  unfold debtMax
  rw [Int.natCast_ediv]
  omega

private theorem debt_max_le {n : Nat} (hi : n ≤ 97) : debtMax n ≤ 381 := by
  have h : contact n ≤ 6860 :=
    Nat.mul_le_mul (by omega : n+1 ≤ 98) (by omega : n-27 ≤ 70)
  unfold debtMax
  omega

private theorem band_min_terminal_scan :
    (List.range 13).all (fun i => decide (debtMax (85+i) < 18+8*(85+i-51))) = true := by
  decide +kernel

private theorem band_min_terminal {n k : Nat} (lo : 85 ≤ n) (hi : n ≤ 97)
    (debt : 18+8*k ≤ debtMax n) : 51 ≤ n-1-k := by
  have h := of_decide_eq_true (List.all_eq_true.mp band_min_terminal_scan (n-85)
    (List.mem_range.mpr (by omega)))
  rw [show 85+(n-85)=n by omega] at h
  omega

def baselineCheck (m : Nat) (r : Prices) : Bool :=
  decide (0 < (m : Int)-2*r.baselineSlope ∧
    ((m : Int)-2*r.baselineSlope)*((r.floor : Int)-1) < (m : Int)*r.baselineIntercept) &&
  (List.range 15).all fun d => decide
    (r.baselineSlope*d+r.baselineIntercept ≤ (d : Int)*d+cap13Floor (m-d-1))

private theorem baseline_valid {n m : Nat} {r : Prices} (check : baselineCheck m r = true)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 14 m r.floor := by
  obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp check
  have arithmetic := of_decide_eq_true arith
  apply comparisonEdgeFloor_supportingLine (slope := r.baselineSlope)
    (intercept := r.baselineIntercept) (b := fun d => cap13Floor (m-d-1))
  · intro d _ _
    exact cap13Floor_valid nine ten _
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
    (r.slope*d+r.intercept ≤ (d : Int)*d+cap13Floor (m-d-1) ∧
      r.inactiveSlope*d+r.inactiveIntercept ≤ (d : Int)*d+cap13Floor (m-d-1))

inductive Slot (m : Nat) (r : Prices) where
  | ordinary (certificate : OrdinaryCertificate m r)
  | priced (active : Order85Numerics.Cap14Band.priced m = true) (lines : linesCheck m r = true)
      (certificate : Certificate m r)

structure Datum (m : Nat) where
  prices : Prices
  baseline : baselineCheck m prices = true
  slot : Slot m prices

private def lookup {m weight loss rho : Nat} (C : Potential m weight loss rho) (j : Nat) (g : Int) : Int :=
  Order85Numerics.Cap14Band.value C.rows j g.toNat

private theorem lookup_bounds {m weight loss rho : Nat} (C : Potential m weight loss rho) :
    (∀ g : Int, 0 ≤ g → g ≤ gapLimit m 0 →
      lookup C 0 g ≤ (weight : Int)*(28-2*min 5 (g/27))) ∧
    (∀ j g g' s e b (h : Nat), j < depth m → 0 ≤ g → g ≤ gapLimit m (j+1) →
      0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
      s ≤ g/((27+1+j : Nat) : Int) → s ≤ 5 → 0 ≤ e → e ≤ b → s+b ≤ 6 →
      27+(j+1) ≤ h → h ≤ m+1+(j+1) → (h : Int)*s ≤ g →
      18+8*((j+1 : Nat) : Int) ≤ (h : Int)*e+
        max 0 (5-s-e)*min (h : Int) (g-(h : Int)*s) →
      lookup C (j+1) g ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+(rho : Int)*e+lookup C j g') := by
  constructor
  · intro g g0 upper
    have gb : g.toNat ≤ bound m 0 := by
      simp only [gapLimit, bound] at *
      omega
    have h := C.base gb
    have sBound : min 5 (g.toNat/27) ≤ 5 := min_le_left _ _
    have hCast : (Order85Numerics.Cap14Band.value C.rows 0 g.toNat : Int) ≤
        (weight : Int) * ((28-2*min 5 (g.toNat/27) : Nat) : Int) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2*min 5 (g.toNat/27) ≤ 28)] at hCast
    push_cast at hCast
    rw [Int.toNat_of_nonneg g0] at hCast
    exact hCast
  · intro j g g' s e b h hj g0 upper g'0 gap s0 smax s5 e0 eb sum hmin hmax fit energy
    have b0 : 0 ≤ b := by omega
    let G := g.toNat
    let S := s.toNat
    let B := b.toNat
    let E := e.toNat
    have ge : (G : Int) = g := Int.toNat_of_nonneg g0
    have se : (S : Int) = s := Int.toNat_of_nonneg s0
    have be : (B : Int) = b := Int.toNat_of_nonneg b0
    have ee : (E : Int) = e := Int.toNat_of_nonneg e0
    have gb : G ≤ bound m (j+1) := by simp only [gapLimit, bound] at *; omega
    have sb : S+B ≤ 6 := by omega
    have sdiv : S ≤ G/(28+j) := by
      have div := Int.natCast_ediv G (28+j)
      rw [ge, Nat.cast_add, Nat.cast_ofNat] at div
      have norm : ((27+1+j : Nat) : Int) = 28+(j : Int) := by push_cast; rfl
      rw [norm] at smax
      omega
    have permit : Order85EnergyEnvelope.allows 27 18 (j+1) G (m+1+(j+1)) S E = true := by
      apply Order85EnergyEnvelope.allows_of_sample hmin hmax
      · have fit' : (h : Int)*(S : Int) ≤ G := by rw [se,ge]; exact fit
        exact_mod_cast fit'
      · unfold Order85EnergyEnvelope.valueAt
        rw [se,ge,ee]
        exact energy
    have step := C.step hj gb (le_min (by omega) sdiv) (show E ≤ B by omega) sb permit
    let next := G+14-2*S-B
    have sub₁ : 2*S ≤ G+14 := by omega
    have sub₂ : B ≤ G+14-2*S := by omega
    have nextEq : (next : Int) = g+14-2*s-b := by
      unfold next
      push_cast [Nat.cast_sub sub₂, Nat.cast_sub sub₁]
      rw [ge,se,be]
    have nextBound : next ≤ bound m j := by
      unfold bound at gb ⊢
      omega
    have mono := C.antitone (show j ≤ depth m by omega)
      (show g'.toNat ≤ next by omega) nextBound
    have scaled : (Order85Numerics.Cap14Band.value C.rows (j+1) G : Int) +
          (loss : Int)*B ≤
        (weight : Int)*((40-4*S : Nat) : Int) + (rho : Int)*E +
          (Order85Numerics.Cap14Band.value C.rows j g'.toNat : Int) := by
      have lower := Nat.le_trans step (Nat.add_le_add_left mono _)
      exact_mod_cast lower
    rw [Nat.cast_sub (by omega : 4*S ≤ 40)] at scaled
    push_cast at scaled
    rw [se,be,ee] at scaled
    change (Order85Numerics.Cap14Band.value C.rows (j+1) G : Int) ≤ _
    change _ ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+(rho : Int)*e+
      (Order85Numerics.Cap14Band.value C.rows j g'.toNat : Int)
    linarith only [scaled]


/-- The same terminal walk supplies the ordinary comparison budget
and, when needed, the strict priced comparison. -/
theorem terminal {n k m : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Links G r} (lo : 85 ≤ n) (hi : n ≤ 97)
    (facts : Facts G (defaultParams n)) (cap14 : safeSetCap n = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources n G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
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
  have contactIneq := contact_bound lo cap14 facts done ret src
  change 28*X+18*D ≤ (contact n : Int) at contactIneq
  have pureBound : X ≤ Order85Numerics.Cap14Band.pure n D := by
    unfold Order85Numerics.Cap14Band.pure
    exact (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => graphPureExcess_nonneg G (active G) v
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have wb : widthBase n = 20*(n : Int) := by norm_num [widthBase,capWidthCoeff,cap14]
  have normalized : W ≤ upper n D := by dsimp [W,upper]; rw [wb]; omega
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floor := baseline_valid (n := n) d.baseline nine ten
  have edges (s : Bool) : (d.prices.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := edges false
  have right := edges true
  rw [price] at lower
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
    have comparison := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
      size (fun i _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe)
      (fun i id _ => (lines i id).1) (fun i id _ => (lines i id).2)
    change
      4*((m : Int)*d.prices.intercept+(d.prices.inactiveIntercept-d.prices.intercept)*I)+
        4*(d.prices.inactiveSlope-d.prices.slope)*S+((m : Int)-2*d.prices.slope)*p ≤
        ((m : Int)-2*d.prices.slope)*W at comparison
    rw [← hw,← hl] at comparison
    have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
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
    change (d.prices.weight m : Int)*upper n D <
      4*(m : Int)*d.prices.intercept+(d.prices.loss : Int)*Order85Numerics.Cap14Band.pure n D+
        lookup C.potential k (D-b)-
          (2*(d.prices.weight m : Int)-d.prices.loss+d.prices.rho)*(b-(18+8*(k : Int))) at strict
    have inactiveMono := Int.mul_nonneg
      (show 0 ≤ 4*(d.prices.inactiveIntercept-d.prices.intercept)+10*(d.prices.loss : Int) by
        rw [hl]
        linarith only [coeff]) (show 0 ≤ I by dsimp [I]; omega)
    unfold upper at strict
    linarith only [necessary,strict,inactiveMono]

theorem exclude {n : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Links G r} (lo : 85 ≤ n) (hi : n ≤ 97)
    (facts : Facts G (defaultParams n)) (cap14 : safeSetCap n = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources n G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (data : ∀ m, 51 ≤ m → m ≤ 96 → Nonempty (Datum m)) : False := by
  have cap18 : safeSetCap n ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,_,blo,_,bhi,paid,possible,coupled⟩ :=
    leastSlack_priced_walk facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual (limit := 5) (Or.inr ⟨rfl, by decide⟩) facts.bad
  let m := n-1-k
  have length := (accounting w.walk).1
  have size : P.card = m := by dsimp [m]; omega
  have mk : rootDepth n m = k := by unfold rootDepth m; omega
  have mn : m < n := by dsimp [m]; omega
  have dm := debt_max (contact_bound lo cap14 facts done ret src)
    (Finset.sum_nonneg fun v _ => graphPureExcess_nonneg G (active G) v)
  have mlo : 51 ≤ m := band_min_terminal lo hi (by omega)
  have mhi : m ≤ 96 := by omega
  let d := Classical.choice (data m mlo mhi)
  have count : supportSize G ≤ n := by have := inactiveVertices_card G; omega
  apply terminal lo hi facts cap14 stop done ret src nine ten w.walk good size mk mn blo bhi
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

end Band

end Erdos151.GeneralLower.PaidDeletion
