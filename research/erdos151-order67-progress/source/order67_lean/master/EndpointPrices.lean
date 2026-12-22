import order67_lean.lowerprices.Wide26

/-! Reuse the H26 vertex and pair prices for every H ≤ 25. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {k : V → Nat}

/-- Lower the number of highs, allowing both vertex prices to rise at a
fixed rate. Pair columns and private inequalities are unchanged. -/
private def shiftPrice (c : Book) (rate : Int) (n : Nat) : Book :=
  let gain := rate * (26 - (n : Int))
  { c with H := n, high := c.high + gain, low := c.low + gain }

/-- The only possible jump in clipFloor up to 26 is the two-unit
improvement at b = d = 10, t = 7 when H increases from 25 to 26. -/
private def clipGain (p : Key) : Int := if p.b = 10 ∧ p.t = 7 then 2 else 4

private theorem clipStep (p : Key) (d n : Nat) (hn : n ≤ 25) :
    baseClip n p d + clipGain p ≤ baseClip (n+1) p d := by
  have le : clipGain p ≤ 4 := by unfold clipGain; split <;> omega
  have inc : (clipFloor (n+1) d p.b p.t : Int) ≤
      clipFloor n d p.b p.t + (4 - clipGain p) := by
    unfold clipFloor
    split
    · omega
    split
    · unfold clipGain
      split <;> split <;> split <;> omega
    all_goals omega
  unfold baseClip
  omega

private def privGain (i : PrivateRate) : Int := (i.den : Int) * 4

private theorem privateStep (p : Key) (n : Nat) (r : Rates) :
    ps r (privateV (n+1) p) = ps r (privateV n p) + ps r privGain := by
  have v (i : PrivateRate) : privateV (n+1) p i = privateV n p i + privGain i := by
    unfold privateV privGain
    rw [show ((n+1 : Nat) : Int) - p.t - 1 = (n : Int) - p.t - 1 + 1 by omega,
      Int.mul_add, Int.mul_one]
    omega
  unfold ps
  induction r.priv with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,v,Int.mul_add] at ih ⊢
    omega

private def vertexGain (c : Book) (p : Key) : Int :=
  let r := c.rates p
  (r.clip : Int) * clipGain p + (if p.high then (r.back : Int) * 4 else 0) + ps r privGain

private theorem vertexStep (c : Book) (rate : Int) (p : Key) (d k n : Nat)
    (hn : n ≤ 25) (price : rate ≤ vertexGain c p) :
    vertexBill (shiftPrice c rate n) p d k ≤ vertexBill (shiftPrice c rate (n+1)) p d k := by
  have baseEq : base (shiftPrice c rate n) p d k =
      base (shiftPrice c rate (n+1)) p d k + rate := by
    simp only [base,points,shiftPrice,
      show 26 - ((n+1 : Nat) : Int) = 26 - (n : Int) - 1 by omega,
      Int.mul_sub,Int.mul_one]
    cases p.high <;> simp <;> omega
  have clip := Int.mul_le_mul_of_nonneg_left (clipStep p d n hn)
    (Int.natCast_nonneg (c.rates p).clip)
  rw [Int.mul_add] at clip
  have back : baseBack n p d = baseBack (n+1) p d + 4 := by unfold baseBack; omega
  unfold vertexGain at price
  simp only [vertexBill,baseEq]
  simp only [shiftPrice,privateStep,back,Int.mul_add]
  cases e : p.high <;> simp [e] at price ⊢ <;> omega

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem checkedBelow {c : Book} {rate : Int}
    (slope : ∀ p ∈ groups, rate ≤ vertexGain c p)
    {n m : Nat} (le : n ≤ m) (top : m ≤ 26)
    (h : Checked (shiftPrice c rate m)) : Checked (shiftPrice c rate n) := by
  induction le with
  | refl => exact h
  | @step m _ ih =>
    apply ih (by omega)
    refine ⟨fun p hp => ?_,h.pair⟩
    have a := h.single p hp
    simp only [localTest,Bool.and_eq_true] at a ⊢
    refine ⟨⟨⟨List.all_eq_true.mpr ?_,a.1.1.2⟩,a.1.2⟩,a.2⟩
    intro u hu
    apply decide_eq_true
    exact Int.le_trans (vertexStep c rate p u.1 u.2 m (by omega) (slope p hp))
      (of_decide_eq_true (List.all_eq_true.mp a.1.1.1 u hu))

/-- A checked book for at most 26 highs stays valid at any smaller
population when all its prices are left unchanged. -/
theorem population_le {c : Book} {n : Nat} (le : n ≤ c.H) (top : c.H ≤ 26)
    (h : Checked c) : Checked { c with H := n } := by
  have slope (p : Key) (_ : p ∈ groups) : 0 ≤ vertexGain c p := by
    have nonneg (r : Rates) : 0 ≤ ps r privGain := by
      unfold ps
      induction r.priv with
      | nil => simp
      | cons i xs ih =>
        rw [List.map_cons,List.sum_cons]
        exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
          (Int.mul_nonneg (Int.natCast_nonneg _) (by decide))) ih
    have := nonneg (c.rates p)
    simp only [vertexGain,clipGain]
    split <;> split <;> omega
  have eq : shiftPrice c 0 c.H = c := by cases c; simp [shiftPrice]
  have src : Checked (shiftPrice c 0 c.H) := eq.symm ▸ h
  simpa only [shiftPrice,Int.zero_mul,Int.add_zero] using checkedBelow slope le top src

private theorem checkedShift {c : Book} {rate : Int}
    (h : Checked c) (base : c.H = 26)
    (scan : groups.all (fun p => decide (rate ≤ vertexGain c p)) = true)
    {n : Nat} (hi : n ≤ 25) : Checked (shiftPrice c rate n) := by
  apply checkedBelow (m := 26) (fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp scan p hp)) (by omega) (by decide)
  have eq : shiftPrice c rate 26 = c := by
    cases c
    simp only at base
    simp [shiftPrice,base]
  exact eq.symm ▸ h

private theorem shiftFull {n : Nat} (hi : n ≤ 25) :
    Checked (shiftPrice P26_excess.book 0 n) :=
  checkedShift P26_excess.columns rfl (by decide +kernel) hi

/-- Full excess at the actual number of highs, before any deletion argument. -/
theorem endpoint_bound (h4 : K4Free G) (cap : Cap G) (hi : highCount G ≤ 25)
    (L : Links G k) (h : LowerPrices.Inputs L) :
    full G ≤ 112 ∧ (13 ≤ highCount G → full G ≤ 102) ∧
    (24 ≤ highCount G → full G ≤ 94) ∧ (highCount G = 25 → full G ≤ 93) := by
  have cert := full_bound h4 cap rfl L h (shiftFull hi)
    P26_excess.privOK ⟨rfl,rfl,rfl,rfl,rfl⟩
  have tab : (List.range 26).all (fun n => decide (
      (shiftPrice P26_excess.book 0 n).upper =
        -983938586 + 72478952 * (26 - (n : Int)))) = true := by decide +kernel
  rw [of_decide_eq_true (List.all_eq_true.mp tab (highCount G)
      (List.mem_range.mpr (by omega)))] at cert
  unfold scale at cert
  omega

private def endpointWide : Book := { wide with f := {wide.f with cut := 71457142903} }

private theorem shiftWide {n : Nat} (hi : n ≤ 25) :
    Checked (shiftPrice endpointWide 860000000 n) :=
  checkedShift (c := endpointWide) (rate := 860000000)
    ⟨wide_checked.single,wide_checked.pair⟩ rfl (by decide +kernel) hi

private theorem wide_upper_endpoint {n : Nat} (hi : n ≤ 25) :
    (shiftPrice endpointWide 860000000 n).upper ≤ -172870537 - 13337574105 * (25 - (n : Int)) := by
  have tab : (List.range 26).all (fun n => decide (
      (shiftPrice endpointWide 860000000 n).upper ≤ -172870537 - 13337574105 * (25 - (n : Int)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab n (List.mem_range.mpr (by omega)))

/-- A single affine allowance for all 0 through 25 highs, including
supports larger than the 41 covered by the original loss table. -/
noncomputable def endpointLoss (G : Host) : Int :=
  (3 * (supportSize G : Int) + 9 * exc (J G) + 7 * debt G - 57) / 7

/-- The signed price is stronger at smaller high counts. Measure the
remaining margin in thirds of a unit, rounding down. -/
noncomputable def headroom (G : Host) : Int :=
  (172870536 + 13337574105 * (25 - (highCount G : Int))) / 1300000000

/-- No live-deletion or density hypothesis enters this upper bound. -/
theorem endpoint_strict (h4 : K4Free G) (cap : Cap G) (hi : highCount G ≤ 25)
    (L : Links G k) (h : LowerPrices.Inputs L) :
    width3 G k + 3 * (endpointLoss G - 1336) + headroom G < 0 := by
  have cut : CutRow (shiftPrice endpointWide 860000000 (highCount G)) G (endpointLoss G) := by
    have := support_bound h4 cap
    have := internal_le_debt h4 cap
    have := debt_upper G
    change scale * (39 * endpointLoss G + 0) -
      (1671428571 * (supportSize G : Int) + 5014285714 * exc (J G) +
      3900000000 * debt G) + 103071428571 ≤ 71457142903
    unfold scale endpointLoss
    omega
  have pay := slice_bound h4 cap rfl L h (shiftWide hi) P26_e30.privOK rfl cut
  have upper := Int.le_trans pay (wide_upper_endpoint hi)
  change 100000000 * (13 * width3 G k - 0 + (39 * endpointLoss G + 0) - 39 * 1336) ≤ _
    at upper
  unfold headroom
  omega

theorem endpoint_price (h4 : K4Free G) (cap : Cap G) (hi : highCount G ≤ 25)
    (L : Links G k) (h : LowerPrices.Inputs L) :
    width3 G k + 3 * (endpointLoss G - 1336) < 0 := by
  have := endpoint_strict h4 cap hi L h
  unfold headroom at this
  omega

theorem endpoint_exclude (h4 : K4Free G) (cap : Cap G) (hi : highCount G ≤ 25)
    (L : Links G k) (h : LowerPrices.Inputs L)
    (row : DeletionRow G k false (endpointLoss G)) : False :=
  Int.not_lt_of_ge row (endpoint_price h4 cap hi L h)

/-- Existing unweighted loss payments also suffice wherever their table
is defined. Its constant 107 leaves seven additional units of slack. -/
theorem endpoint_table (h4 : K4Free G) (cap : Cap G)
    (size : 21 ≤ supportSize G) (small : supportSize G ≤ 41)
    (lo : 8 ≤ exc (J G)) (hi : exc (J G) ≤ 102)
    (den : 14 * (supportSize G : Int) ≤ 48 * exc (J G)) :
    loss26 G + 7 ≤ endpointLoss G := by
  have := internal_le_debt h4 cap
  have := debt_upper G
  have := internal_even G
  have := loss_bound (e := (exc (J G)).toNat) (d := (debt G).toNat) size small
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [loss26,endpointLoss]
  omega

/-- At most twelve highs require less than the full H26 price. This
smaller full book has one rate vector per bare degree and live status.
All rates are integers and the Lean checks below validate every column. -/
private def mkLow (x y z : Int) (r c u : Nat) : Rates :=
  ⟨x,y,z,r,c,0,u,0,0,[],[]⟩

private def lowRate (b : Nat) (a : Bool) : Rates :=
  match b,a with
  | 0, false => mkLow (-1000000000) (-1000000000) 0 4988200 0 6357720
  | 0, true => mkLow (-1000000000) (-1000000000) 0 4988200 0 4988200
  | 1, false => mkLow 0 8633305 (-9976400) 2890030 0 4988200
  | 1, true => mkLow (-22870629) (-22870629) (-9976400) 4988200 0 5609684
  | 2, false => mkLow (-20253165) (-30519202) (-19952800) 4985518 0 4988200
  | 2, true => mkLow (-30519202) (-30519202) (-19952800) 4985518 0 6454870
  | 3, false => mkLow (-19527283) (-23671601) (-29929200) 4076825 0 4988200
  | 3, true => mkLow (-26818279) (-40549238) (-29929200) 4988200 0 7295645
  | 4, false => mkLow (-25458333) (-30766622) (-39905600) 4000249 0 4988200
  | 4, true => mkLow (-50525638) (-50525638) (-39905600) 4988200 0 9032396
  | 5, false => mkLow (-26174641) (-26174641) (-49882000) 3271830 0 4988200
  | 5, true => mkLow (-60502038) (-60502038) (-49882000) 4988200 0 11159756
  | 6, false => mkLow (-38745194) (-50965866) (-59858399) 4025192 0 4988200
  | 7, false => mkLow (-43313665) (-56004294) (-69834799) 3778293 0 6253271
  | 8, false => mkLow (-57905387) (-63582247) (-79811199) 3010282 1419215 4988200
  | 9, false => mkLow (-59442781) (-59159602) (-90241747) 2594636 1251105 5727865
  | 10, false => mkLow (-76238373) (-83467320) (-99763999) 3180963 1807237 19519290
  | 11, false => mkLow (-83236367) (-83488774) (-110533589) 2953797 2034403 4988200
  | 12, false => mkLow (-354380908) (-462149248) 0 4465212 26942085 0
  | 13, false => mkLow (-506256547) (-685073261) 0 0 44704179 0
  | _, _ => mkLow 0 0 0 0 0 0

private def lowBook : Book :=
  ⟨12,false,false,-233341747,-130873203,0,0,0,0,0,0,
    ⟨1024,128,128,32,0,0,0,0⟩,fun p => lowRate p.b p.a⟩

private def lowKeys : List Key := [
  ⟨0,0,false,false⟩,⟨0,0,false,true⟩,⟨0,0,true,false⟩,⟨1,0,false,false⟩,
  ⟨1,0,false,true⟩,⟨1,0,true,false⟩,⟨2,0,false,false⟩,⟨2,0,false,true⟩,
  ⟨2,0,true,false⟩,⟨3,0,false,false⟩,⟨3,0,false,true⟩,⟨3,0,true,false⟩,
  ⟨4,0,false,false⟩,⟨4,0,false,true⟩,⟨4,0,true,false⟩,⟨5,0,false,false⟩,
  ⟨5,0,false,true⟩,⟨5,0,true,false⟩,⟨6,0,false,false⟩,⟨6,0,false,true⟩,
  ⟨7,0,false,false⟩,⟨7,0,false,true⟩,⟨8,1,false,false⟩,⟨8,1,false,true⟩,
  ⟨9,2,false,false⟩,⟨9,2,false,true⟩,⟨10,3,false,false⟩,⟨10,3,false,true⟩,
  ⟨11,5,false,false⟩,⟨11,5,false,true⟩,⟨12,7,false,true⟩,⟨13,8,false,true⟩]

private def projectLow (p : Key) : Key :=
  { p with t := if p.b ≤ 10 then p.b - 7 else if p.b = 11 then 5 else p.b - 5 }

private def simplePair (p q : Key) : Bool :=
  decide (bareEnd lowBook p q + bareEnd lowBook q p ≤ lowBook.f.bare) &&
  (p.pure || q.pure || decide (markEnd lowBook p q + markEnd lowBook q p ≤ lowBook.f.mark ∧
      unitBill lowBook p q ≤ lowBook.f.unit ∧ unitBill lowBook q p ≤ lowBook.f.unit))

private theorem lowScan : lowKeys.all (fun p => lowKeys.all (simplePair p)) = true := by
  decide +kernel

private theorem lowLocal : groups.all (localTest lowBook) = true := by decide +kernel

private theorem lowNoBack (p : Key) : (lowBook.rates p).back = 0 ∧
    (lowBook.rates p).priv = [] := by
  change (lowRate p.b p.a).back = 0 ∧ (lowRate p.b p.a).priv = []
  unfold lowRate
  split <;> exact ⟨rfl,rfl⟩

private theorem lowProject {p : Key} (hp : p ∈ groups) :
    projectLow p ∈ lowKeys ∧ (projectLow p).t ≤ p.t := by
  have scan : groups.all (fun q =>
      lowKeys.any (fun r => decide (projectLow q = r)) &&
      decide ((projectLow q).t ≤ q.t)) = true := by decide +kernel
  have test := List.all_eq_true.mp scan p hp
  simp only [Bool.and_eq_true] at test
  obtain ⟨a,b⟩ := test
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp a
  exact ⟨(of_decide_eq_true e).symm ▸ hr,of_decide_eq_true b⟩

/-- At fixed degree, activity and purity the two end charges decrease as
the number of bare high neighbours increases. -/
private theorem lowEnd (p q : Key) (hq : q ∈ groups) :
    bareEnd lowBook p q ≤ bareEnd lowBook (projectLow p) (projectLow q) ∧
    markEnd lowBook p q ≤ markEnd lowBook (projectLow p) (projectLow q) := by
  have tq := (lowProject hq).2
  have b := Int.mul_le_mul_of_nonneg_left
    (show clipB p q ≤ clipB (projectLow p) (projectLow q) by
      unfold clipB
      change 2 * ((q.b : Int) - q.t - (if p.high then 0 else 1)) ≤
        2 * ((q.b : Int) - (projectLow q).t - (if p.high then 0 else 1))
      omega) (Int.natCast_nonneg (lowBook.rates p).clip)
  have m := Int.mul_le_mul_of_nonneg_left
    (show clipM q ≤ clipM (projectLow q) by
      unfold clipM
      change 2 * ((q.b : Int) - q.t) - (if q.high then 4 else 0) ≤
        2 * ((q.b : Int) - (projectLow q).t) - (if q.high then 4 else 0)
      omega) (Int.natCast_nonneg (lowBook.rates p).clip)
  have rates : lowBook.rates (projectLow p) = lowBook.rates p := rfl
  simp only [bareEnd,markEnd,rates,ps,(lowNoBack p).1,(lowNoBack p).2,
    show (projectLow p).high = p.high from rfl,
    show (projectLow q).high = q.high from rfl,
    show (projectLow p).a = p.a from rfl,
    show (projectLow q).a = q.a from rfl,
    show rawB (projectLow q) = rawB q from rfl,
    show rawM (projectLow q) = rawM q from rfl,Int.natCast_zero,Int.zero_mul,List.map_nil]
  omega

private theorem lowChecked : Checked lowBook := by
  refine ⟨List.all_eq_true.mp lowLocal,?_⟩
  intro p hp q hq
  have ok := List.all_eq_true.mp (List.all_eq_true.mp lowScan
    (projectLow p) (lowProject hp).1) (projectLow q) (lowProject hq).1
  have a := lowEnd p q hq
  have b := lowEnd q p hp
  simp only [simplePair,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  simp only [pairTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨.inr (Int.le_trans (Int.add_le_add a.1 b.1) ok.1),?_⟩
  rcases ok.2 with h|⟨m,u,v⟩
  · exact .inl h
  · exact .inr ⟨Int.le_trans (Int.add_le_add a.2 b.2) m,u,v⟩

private theorem lowCheckedShift {n : Nat} (hi : n ≤ 12) :
    Checked (shiftPrice lowBook 0 n) := by
  have slope : groups.all (fun p => decide (0 ≤ vertexGain lowBook p)) = true :=
    by decide +kernel
  apply checkedBelow (fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp slope p hp)) hi (by decide)
  have eq : shiftPrice lowBook 0 12 = lowBook := by simp [shiftPrice,lowBook]
  exact eq.symm ▸ lowChecked

/-- The second full book keeps the small cases inside the 12-deletion
budget of the existing comparison floors. -/
theorem endpoint_small (h4 : K4Free G) (cap : Cap G) (hi : highCount G ≤ 12)
    (L : Links G k) (h : LowerPrices.Inputs L) : full G ≤ 99 := by
  have ok : PrivOK (shiftPrice lowBook 0 (highCount G)) := by
    intro p _ i hi
    change i ∈ (lowBook.rates p).priv at hi
    rw [(lowNoBack p).2] at hi
    contradiction
  have cert := full_bound h4 cap rfl L h (lowCheckedShift hi) ok
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  have tab : (List.range 13).all (fun n => decide (
      (shiftPrice lowBook 0 n).upper < -300000000)) = true := by decide +kernel
  have bound := of_decide_eq_true (List.all_eq_true.mp tab (highCount G)
      (List.mem_range.mpr (by omega)))
  unfold scale at cert
  omega

theorem endpoint_full (h4 : K4Free G) (cap : Cap G) (hi : highCount G ≤ 25)
    (L : Links G k) (h : LowerPrices.Inputs L) : full G ≤ 102 := by
  by_cases small : highCount G ≤ 12
  · have := endpoint_small h4 cap small L h
    omega
  exact (endpoint_bound h4 cap hi L h).2.1 (by omega)

end Erdos151.Order67.Master
