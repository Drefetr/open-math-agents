import order67_lean.review.Order67Review
import order67_lean.lowerwave.WaveCheck
import order67_lean.master.Selection

/-! One high-only completion for each original obstruction below 33.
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
  closed : HighCompletion.HighClosed G
  low : 26 ≤ highCount G
  high : highCount G ≤ 32

/-- Derived facts on the actual graph, available to all the middle prices. -/
structure Facts (G : Host) : Prop extends Bad G where
  floor : WitnessCore.OrderFloor G 27
  size : 27 ≤ supportSize G
  top : supportSize G + highCount G ≤ 67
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
theorem facts (a : Local) (b : Bad G) (lo : 26 ≤ highCount G)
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
    · have := omitted_gain b.free w fl proper (by omega)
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

/-- The division into the two different score scales follows the original
27 and 29 large-excess prices and the 87-unit weighted systems. -/
def uses39 (G : Host) : Prop :=
  highCount G = 27 ∨ (highCount G = 29 ∧ 32 ≤ exc (J G))

noncomputable def terminalScore (G : Host) (d : Selection.Data G) : Int :=
  if uses39 G then LowerPrices.score G d.link (decide (highCount G = 27 ∧ exc (J G) ≤ 28)) d.loss
  else Selection.weighted G d d.loss

noncomputable def target (G : Host) : Int := if uses39 G then 39 * 1336 else 87 * 1336

/-- Only the four non-selection inequalities need to be supplied at H32. -/
structure Comparisons32 (G : Host) (d : Selection.Data G) : Prop where
  upper : Selection.Region G → 22 ≤ exc (J G) → 87 * 1336 ≤ Selection.weighted G d d.upperLoss
  exterior : Selection.Region G → 22 ≤ exc (J G) → exc (J G) ≤ 26 →
    Selection.deficit G ≤ 7 → 87 * 1336 ≤ Selection.exterior G d
  previous : Selection.Small G → 87 * 1336 ≤ Selection.weighted G d d.loss
  roots : Selection.Small G → 0 ≤ Selection.allHigh G d

/-- The chosen auxiliary data are parameters, so separate proofs of a
comparison and its signed upper bound must use identical links and losses. -/
structure Lower where
  nine : ComparisonFloors.Nine
  ten : ComparisonFloors.Ten
  room : ∀ G, Fixed G → highCount G ≤ 29 → Room G
  contacts : ∀ G, Fixed G → highCount G ≤ 29 → Facts G →
    ∀ r (L : Links G r), Retained L → Contacts L
  plan26 : ∀ G, Fixed G → highCount G = 26 → Facts G →
    full G ≤ 93 → exc (J G) ≤ 92 →
    ∀ r (L : Links G r), Retained L → Contacts L →
      ∃ p : LiveDeletion.Plan G floors56,
        p.potential (fun _ => True) ≤ width3 G r ∧ p.loss 0 (fun _ => True) ≤ loss26 G
  full3031 : ∀ G, Fixed G → 30 ≤ highCount G → highCount G ≤ 31 → Facts G →
    scale * (full G - 103) ≤ -1
  data : ∀ G : Host, Selection.Data G
  payment : ∀ G, Fixed G → 27 ≤ highCount G → highCount G ≤ 31 → Facts G →
    full G ≤ 102 → exc (J G) ≤ 102 → target G ≤ terminalScore G (data G)
  price : ∀ G, Fixed G → 27 ≤ highCount G → highCount G ≤ 31 → Facts G →
    full G ≤ 102 → exc (J G) ≤ 102 →
    scale * (terminalScore G (data G) - target G) ≤ -1
  comparisons32 : ∀ G, Fixed G → highCount G = 32 → Facts G → Comparisons32 G (data G)
  prices32 : ∀ G, Fixed G → highCount G = 32 → Facts G → Selection.Prices G (data G)

open ComparisonFloors in
/-- The same cap-nine and cap-ten comparison bounds used at 32 pay for
every possible stopping time at 26. No extra elementary bounds enter. -/
theorem live26 (f : Facts G) (tests : LowerDensity.LocalTests G)
    (nine : Nine) (ten : Ten) {r : V → Nat} (p : LiveDeletion.Plan G floors56)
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
    weaken (validStrong13 nine ten (67-i))
      (of_decide_eq_true (List.all_eq_true.mp scan i (List.mem_range.mpr (by omega))))
  have := floor R v.triangleFree S (fromComparison f.cap v) t
  have := floor B w.triangleFree S (fromComparison f.cap w) t
  change 0 ≤ width3 G r + 3 * (loss26 G - 1336)
  omega

theorem fixed (a : Local) (l : Lower) (b : Fixed G) : False := by
  have fl : WitnessCore.OrderFloor G 27 := by
    by_cases h : 30 ≤ highCount G
    · exact Review.original27 a.early b.free b.cap h
    exact fun _ w => order27 b.free b.cap (l.room G b (by omega))
      (Review.data a.early b.free b.cap) w
  have f := facts a b.toBad b.low fl
  have lo := b.low
  have hi := b.high
  by_cases h32 : highCount G = 32
  · have graph := l.comparisons32 G b h32 f
    have top := f.top
    exact Selection.exclude32 b.free b.cap b.bad h32 fl f.rank (f.strict (by omega))
      (fun h => f.span (by omega)) (l.data G)
      ⟨graph.upper,graph.exterior,graph.previous,graph.roots,select b.free b.cap (Selection32.charges12 l.nine l.ten)⟩
      (l.prices32 G b h32 f)
  by_cases h26 : highCount G = 26
  · have bounds := original26 b.free b.cap h26
      (fun r L ret sat => l.contacts G b (by omega) f r L ⟨ret,sat⟩)
    apply WaveCheck.exclude26 b.free b.cap b.bad h26
      (fun Q w => Nat.le_trans (by decide : 21 ≤ 27) (fl Q w))
      (a.density.localTests b.free)
    intro r L ret sat
    have c := l.contacts G b (by omega) f r L ⟨ret,sat⟩
    obtain ⟨p,start,table⟩ := l.plan26 G b h26 f bounds.1 bounds.2.1 r L ⟨ret,sat⟩ c
    exact ⟨c,live26 f (a.density.localTests b.free) l.nine l.ten p start table⟩
  have cap : full G ≤ 102 := by
    by_cases small : highCount G ≤ 29
    · obtain ⟨r,L,ret,sat⟩ := completedLinks b.free
      have c := l.contacts G b small f r L ⟨ret,sat⟩
      have := early b.free b.cap lo small L (c.inputs b.free b.cap ret)
      omega
    have := l.full3031 G b (by omega) (by omega) f
    unfold scale at this
    omega
  have e : exc (J G) ≤ 102 := by
    have := crossing_identity b.free
    have := crossing_nonneg G
    omega
  exact LowerPrices.exclude (l.price G b (by omega) (by omega) f cap e) (by decide)
    (l.payment G b (by omega) (by omega) f cap e)

theorem lower33 (a : Local) (l : Lower) (small : Endpoint25.Through25) :
    ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → 33 ≤ highCount G :=
  HighCompletion.lower33_of_cases small
    (fun _ k c bad cl lo hi => fixed a l ⟨⟨k,c,bad⟩,cl,lo,hi⟩)

end Erdos151.Order67.Master
