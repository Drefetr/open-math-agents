import order67_lean.master.Exclude28
import order67_lean.master.Small29
import order67_lean.master.ContactBounds
import order67_lean.master.FuelAssignment
import order67_lean.master.Reduced27
import order67_lean.review.Order67Review
import order67_lean.lowerwave.WaveCheck
import order67_lean.master.Selection
import order67_lean.master.Room
import order67_lean.master.Ceiling
import order67_lean.master.Budget
import order67_lean.master.Signing
import order67_lean.master.NoPure
import order67_lean.master.ActiveFive
import order67_lean.master.ContactFloor
import order67_lean.master.PureTwelve

/-! Apply count-specific comparisons to the same completed host.
The local census, price comparisons and coverage fields remain premises. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical

/-- Data shared by the original and reduced arguments. -/
structure Local where
  early : Review.Early
  density : LowerDensity.Tables
  paths : PathRank.LocalTables

structure Bad (G : Host) : Prop where
  free : K4Free G
  cap : Cap G
  bad : ¬ Colourable (marked G)

structure Fixed (G : Host) : Prop extends Bad G where
  stop : NoSigning G
  done : Complete G
  low : 26 ≤ Reduction.highCount G
  high : Reduction.highCount G ≤ 32

/-- Derived facts on the actual graph, available to all the middle prices. -/
structure Facts (G : Host) : Prop extends Bad G where
  floor : WitnessCore.OrderFloor G 27
  size : 27 ≤ supportSize G
  top : supportSize G + Reduction.highCount G ≤ 67
  rank : RankBound G
  individual : ∀ Q, Witness G Q → 18 ≤ exc Q
  bottom : 18 ≤ exc (J G)
  even : exc (J G) % 2 = 0
  strict : supportSize G ≤ 37 → (supportSize G : Int) < 2 * exc (J G)
  span : exc (J G) ≤ 24 → ∀ Q, Witness G Q → order Q = supportSize G
  skip : exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G

variable {G : Host}

/-- At order 38 or above the weak numerical bound already rules out F ≤ 16.
Thus the small-order strictness argument need only see orders through 37. -/
theorem facts (a : Local) (b : Bad G)
    (fl : WitnessCore.OrderFloor G 27) : Facts G := by
  have tests := a.density.localTests b.free
  have rank := PathRank.rankOfTables b.free b.cap a.paths
  have top := support_bound b.free b.cap
  have each : ∀ Q, Witness G Q → 18 ≤ exc Q := by
    intro Q w
    by_cases sm : order Q ≤ 31
    · exact LowerDensity.pathFloor fl rank w sm
    have parity := LowerDensity.even_exc Q
    have weak := LowerDensity.weakPrice b.free b.cap w (tests Q w)
    by_cases e : exc Q ≤ 16
    · have := LowerDensity.individual b.free b.cap w (tests Q w) (by omega)
      omega
    omega
  have span : exc (J G) ≤ 24 → ∀ Q, Witness G Q → order Q = supportSize G := by
    intro e Q w
    have hi : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
    have lb : 27 ≤ order Q := fl Q w
    by_cases proper : order Q < supportSize G
    · have := proper_gain b.free b.cap tests w proper
      have := each Q w
      omega
    omega
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp b.bad
  exact ⟨b,fl,Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w),by omega,rank,
    each,Int.le_trans (each Q w) (exc_le b.free w),internal_even G,
    fun h => LowerDensity.transfer b.free b.bad fl h
      (LowerDensity.strict b.free b.cap h tests),span,
    fun e => skipMiddle b.free b.bad rank e (span (by omega))⟩

/-- A single retained link assignment is used throughout a price comparison. -/
structure Retained {r : V → Nat} (L : Links G r) : Prop where
  retains : ∀ v, Retains G v (r v)
  saturated : ∀ v, ∃ I, count I = r v ∧ Saturated (L.F v) ((marked G).adj v) I

/-- The retained links pay every contact row on the completed graph.
The only catalogue used in this step is the small link census. -/
theorem contact_inputs (small : LowerDensity.Small.Census)
    (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    {r : V → Nat} {L : Links G r} (ret : Retained L) : LowerPrices.Inputs L := by
  have heavy := heavy_residuals k cap stop L (pure_floors k cap done)
  have floors : Pay.Floors G (income L) :=
    ⟨fun v _ => physical_floor k cap v,fun v h => (heavy v h).1,fun v h => (heavy v h).2⟩
  have src : Contacts L :=
    ⟨noPure k cap,active_five k cap small L ret.saturated floors,
      floors,fuel_split k cap L,pure_lifts k cap L floors (pure_eleven k cap done)⟩
  exact src.inputs k cap ret.retains

/-- Only the four non-selection inequalities need to be supplied at H32. -/
structure Comparisons32 (G : Host) (d : Selection.Data G) : Prop where
  upper : Selection.Region G → 22 ≤ exc (J G) → 87 * 1336 ≤ Selection.weighted G d d.upperLoss
  exterior : Selection.Region G → 22 ≤ exc (J G) → exc (J G) ≤ 26 →
    Selection.deficit G ≤ 7 → 87 * 1336 ≤ Selection.exterior G d
  previous : Selection.Small G → 87 * 1336 ≤ Selection.weighted G d d.loss
  roots : Selection.Small G → 0 ≤ Selection.allHigh G d

/-- The only remaining terminal correction. If the crossing credit covers
the star and leaf saving, the untrimmed colouring already suffices. -/
def Trimming (G : Host) (r : V → Nat) (limit : Nat := 11) : Prop :=
  ∀ j P p a, Walk G j P p a → Colourable (inherited G P) → j ≤ limit →
    6*a < Trim.saving G r →
    ∃ D c, Trim.Valid G P D c ∧
      Trim.saving G r ≤ 3 * (mass (marked G) P P - mass D P P) + 6*a

/-- On a reduced host the premise triggering a trim never occurs.
Credit is nonnegative at every step, with no bound on the walk length. -/
theorem trimming {r : V → Nat} (stop : NoSigning G) (ret : ∀ x, Retains G x (r x))
    (k : K4Free G) (limit : Nat) : Trimming G r limit := by
  have nonnegative {j P p a} (w : Walk G j P p a) : 0 ≤ a := by
    induction w with
    | root => exact Int.le_refl _
    | step _ hx ih => exact Int.add_nonneg ih (pay_step k hx).2.1
  intro j P p a w _ _ gap
  rw [saving_zero stop ret] at gap
  have := nonnegative w
  omega

open ComparisonFloors in
theorem terminal_floor (k : K4Free G) (cap : Cap G) (tests : LowerDensity.LocalTests G)
    (nine : Selection32.Nine34) (ten : Ten) {r : V → Nat} {m : Nat} (trim : Trimming G r m)
    {j : Nat} {P : Set67} {p a : Int} (w : Walk G j P p a)
    (c : Colourable (inherited G P)) (lim : j ≤ m) :
    3 * (4 * (val strong13 (67-j) : Int) + p) ≤ width3 G r := by
  have retained : ∃ D b, Trim.Valid G P D b ∧
      Trim.saving G r ≤ 3 * (mass (marked G) P P - mass D P P) + 6*a := by
    by_cases gap : 6*a < Trim.saving G r
    · exact trim j P p a w c lim gap
    obtain ⟨b,good⟩ := c
    exact ⟨_,b,Trim.untrimmed good,by omega⟩
  obtain ⟨D,b,v,bill⟩ := retained
  obtain ⟨sz,_,_,_,eq⟩ := accounting k cap tests w
  have := payment_floor nine ten cap sz v
  unfold Trim.saving at bill
  unfold residual at eq
  omega

/-- The two comparisons refer to the very same paid deletion sequence. -/
theorem unweighted (f : Facts G) (tests : LowerDensity.LocalTests G)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {r : V → Nat} (trim : Trimming G r) (small : supportSize G ≤ 43)
    (hi : exc (J G) ≤ 102) {cutoff : Int}
    (rate : cutoff ≤ 57 ∨ (exc (J G) ≤ 97 ∧ cutoff ≤ 107)) :
    DeletionRow G r false (allowanceLoss G cutoff) := by
  obtain ⟨j,P,p,a,w,c,_,lim,low⟩ :=
    paid_walk f.free f.cap f.bad small f.floor f.individual hi rate
  have := terminal_floor f.free f.cap tests nine ten trim w c lim
  change 0 ≤ width3 G r + 3 * (allowanceLoss G cutoff - 1336)
  omega

/-- Directly apply the affine loss to the wide certificate. No tabulated
deletion loss or abstract potential is needed at 26 highs. -/
theorem price26 (f : Facts G) (eq : Reduction.highCount G = 26) {r : V → Nat} (L : Links G r)
    (inputs : LowerPrices.Inputs L) (row : DeletionRow G r false (allowanceLoss G 107)) :
    False := by
  have cut : CutRow wide G (allowanceLoss G 107) := by
    have := f.top
    have := internal_le_debt f.free f.cap
    have := debt_upper G
    have := (excess26 f.free f.cap eq L inputs).2.1
    change scale * (39 * allowanceLoss G 107 + 0) -
      (1671428571 * (supportSize G : Int) + 5014285714 * exc (J G) +
        3900000000 * debt G) + 103071428571 ≤ 43457142903
    unfold scale allowanceLoss
    omega
  exact no_slice f.free f.cap eq L inputs wide_checked P26_e30.privOK rfl
    (by rw [wide_upper]; decide) cut row

/-- The chosen auxiliary data are parameters, so separate proofs of a
comparison and its signed upper bound must use identical links and losses. -/
structure Lower where
  nine : Selection32.Nine34
  ten : ComparisonFloors.Ten
  data : ∀ G : Host, Selection.Data G
  payment : ∀ G, Fixed G → 30 ≤ Reduction.highCount G → Reduction.highCount G ≤ 31 → Facts G →
    full G ≤ 88 → exc (J G) ≤ 88 → 87 * 1336 ≤ Selection.weighted G (data G) (data G).loss
  price : ∀ G, Fixed G → 30 ≤ Reduction.highCount G → Reduction.highCount G ≤ 31 → Facts G →
    full G ≤ 88 → exc (J G) ≤ 88 →
    scale * (Selection.weighted G (data G) (data G).loss - 87 * 1336) ≤ -1
  comparisons32 : ∀ G, Fixed G → Reduction.highCount G = 32 → Facts G → Comparisons32 G (data G)
  prices32 : ∀ G, Fixed G → Reduction.highCount G = 32 → Facts G → Selection.Prices G (data G)

open ComparisonFloors in
/-- The same cap-nine and cap-ten comparison bounds used at 32 pay for
every possible stopping time at 26. No extra elementary bounds enter. -/
theorem live26 (f : Facts G) (tests : LowerDensity.LocalTests G)
    (nine : Selection32.Nine34) (ten : Ten) {r : V → Nat} (p : LiveDeletion.Plan G floors56)
    (start : p.potential (fun _ => True) ≤ width3 G r)
    (table : p.loss 0 (fun _ => True) ≤ loss26 G) : Live26 G r := by
  intro _ small _ hi _ _ _ _
  have s : LiveDeletion.State G 0 (fun _ => True) := by
    refine ⟨count_all 67,by decide,?_,?_⟩
    · rw [WitnessCore.live_all]
      exact small
    · intro _
      unfold LiveDeletion.energy
      rw [WitnessCore.live_all]
      simpa [J] using hi
  have fl : WitnessCore.OrderFloor G 21 :=
    fun Q w => Nat.le_trans (by decide : 21 ≤ 27) (f.floor Q w)
  obtain ⟨i,S,R,B,pay,u,t,v,w,l,m⟩ := LiveDeletion.run f.free fl
    (WaveCheck.weakDensity f.free f.cap tests) p 12 s p.root (by decide)
  have scan : (List.range 13).all (fun j =>
      decide (val floors56 j ≤ val strong13 (67-j))) = true := by decide +kernel
  have floor : Floor 13 (67-i) (val floors56 i) :=
    weaken (Selection32.validReduced13 nine ten (67-i))
      (of_decide_eq_true (List.all_eq_true.mp scan i (List.mem_range.mpr (by omega))))
  have := floor R v.triangleFree S (fromComparison f.cap v) t
  have := floor B w.triangleFree S (fromComparison f.cap w) t
  change 0 ≤ width3 G r + 3 * (loss26 G - 1336)
  omega

theorem fixed_facts (a : Local) (b : Fixed G) : Facts G := by
  have inputs := Review.data a.early b.free b.cap
  exact facts a b.toBad fun _ w =>
    order27 b.free b.cap (room26 b.free b.cap b.low inputs) inputs w

theorem reduced_ceiling (small : LowerDensity.Small.Census) (k : K4Free G) (cap : Cap G)
    (stop : NoSigning G) (done : Complete G) (hi : Reduction.highCount G ≤ 31) :
    full G ≤ 88 ∧ exc (J G) ≤ 88 := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have src := contact_inputs small k cap stop done (L := L) ⟨ret,sat⟩
  have := reduced_full k cap hi L (fromInputs src stop)
  have := crossing_identity k
  have := crossing_nonneg G
  omega

/-- The two upper endpoint counts use no price or comparison hypotheses
from the remaining middle interval. -/
theorem pair26_27 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Fixed G) (top : Reduction.highCount G ≤ 27) : False := by
  have f := fixed_facts a b
  have lo := b.low
  obtain ⟨r,L,ret,sat⟩ := completedLinks b.free
  have src := contact_inputs a.density.small b.free b.cap b.stop b.done (L := L) ⟨ret,sat⟩
  by_cases h : Reduction.highCount G = 26
  · obtain ⟨_,e,_⟩ := excess26 b.free b.cap h L src
    have trim := trimming b.stop ret b.free 11
    have := f.top
    exact price26 f h L src (unweighted f (a.density.localTests b.free)
      nine ten trim (by omega) (by omega) (Or.inr ⟨by omega,by decide⟩))
  exact exclude_reduced27 b.free b.cap b.bad (by omega) f.floor f.individual L
    (fromInputs src b.stop) fun _ _ _ _ w c lim =>
      terminal_floor b.free b.cap (a.density.localTests b.free) nine ten
        (trimming b.stop ret b.free 9) w c lim

/-- The three common inputs suffice through 29. At 28 and 29 both
the graph comparison and its opposing price are proved on these links. -/
theorem through29 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Fixed G) (hi : Reduction.highCount G ≤ 29) : False := by
  by_cases sm : Reduction.highCount G ≤ 27
  · exact pair26_27 a nine ten b sm
  have f := fixed_facts a b
  obtain ⟨r,L,ret,sat⟩ := completedLinks b.free
  have src := contact_inputs a.density.small b.free b.cap b.stop b.done (L := L) ⟨ret,sat⟩
  have e := (reduced_ceiling a.density.small b.free b.cap b.stop b.done (by omega)).2
  by_cases h : Reduction.highCount G = 28
  · exact exclude28 b.free b.cap b.stop b.bad h f.floor f.individual f.bottom e nine ten L src ret
  exact exclude29 b.free b.cap b.stop b.bad (by omega) f.floor f.individual f.bottom e nine ten L src ret

theorem fixed (a : Local) (l : Lower) (b : Fixed G) : False := by
  by_cases sm : Reduction.highCount G ≤ 29
  · exact through29 a l.nine l.ten b sm
  have f := fixed_facts a b
  have hi := b.high
  by_cases h32 : Reduction.highCount G = 32
  · have graph := l.comparisons32 G b h32 f
    have top := f.top
    exact Selection.exclude32 b.free b.cap b.bad h32 f.floor f.rank (f.strict (by omega))
      (fun h => f.span (by omega)) (l.data G)
      ⟨graph.upper,graph.exterior,graph.previous,graph.roots,select b.free b.cap (Selection32.reducedCharges12 l.nine l.ten)⟩
      (l.prices32 G b h32 f)
  obtain ⟨cap,e⟩ := reduced_ceiling a.density.small b.free b.cap b.stop b.done (by omega)
  exact LowerPrices.exclude (l.price G b (by omega) (by omega) f cap e) (by decide)
    (l.payment G b (by omega) (by omega) f cap e)

/-- The count refers to the graph after signing and completion. -/
theorem lower33 (a : Local) (l : Lower)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) (lo : 26 ≤ Reduction.highCount G) :
    33 ≤ Reduction.highCount G :=
  Nat.lt_of_not_ge fun hi => fixed a l ⟨b,stop,done,lo,hi⟩

end Erdos151.Order67.Master
