import GeneralLocal
import order67_lean.master.Core

/-! # Structured parametric late-region (`Local28`) hypothesis

This module packages the generalized late-region obligations used by the
parametric lower-order argument, mirroring the treatment of
`GeneralLower.Lower n` and `GeneralLocal.Local n`.

The late witness floor is unified with the individual witness floor
`2 * C + 2` (`C = safeSetCap n = H n - 1`) and the base order floor through
`lateFloorOrder n`.  The former separate `LateUpper` assumption is no longer a
field: it is derived from the individual witness floor, the active/high
disjointness under the safe-set cap, and the support bound
`supportSize G + graphHighCount G ≤ n`.  At order 67 the floor is exactly `28`.

The structure consists of:

* `ledger`: the generalized score-ledger/order-floor obligation;
* `census`: the generalized region high-count bound;
* `pairs`: the generalized paired-census support bound;
* `floor`: the unified late witness order floor;
* `order67Local28 : n = 67 → ∀ a, Master.Local28 a`, exposing the exact
  order-67 master late-region hypothesis for every catalogue. -/

namespace Erdos151.GeneralLocal28

open Classical
open Erdos151.GeneralLower
open Erdos151.GeneralContactEstimates

/-- Unified late-region floor: the one-step base order floor together with
the individual witness floor `2C + 2`. -/
noncomputable def lateFloorOrder (n : ℕ) : ℕ :=
  max ((defaultParams n).orderFloor + 1)
    (Erdos151.GeneralContactEstimates.individualWitnessFloor n)

/-- Generalized late-region ledger obligation under the actual safe-set cap
`H n - 1`. -/
def LateLedger (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → NoSigning G → Complete G →
    ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q ≤ n

/-- Generalized region-census high-count obligation under the actual
safe-set cap. -/
def LateCensus (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → graphHighCount G ≤ n

/-- Generalized paired-census support obligation under the actual safe-set
cap.  The active/high disjointness is now derived from
`highDegreeThreshold n = H n - 8` and the safe cap `H n - 1`. -/
def LatePairs (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) →
    supportSize G + graphHighCount G ≤ n

/-- Generalized late-region witness floor above the high-count threshold.

In the order-67 reduction, after `lower33` produces at least `33` highs,
`chartInputs` and `order28` raise the witness order floor from `27` to `28`.
Parametrically this is `lateFloorOrder n`, which is at least the individual
witness floor `2C + 2` and at least the base order floor. -/
def LateFloor (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → NoSigning G → Complete G →
    ¬ Erdos151.General.Colourable G →
    highCountThreshold n ≤ graphHighCount G →
    OrderFloor G (lateFloorOrder n)

/-- The individual witness floor `2 * C + 2` follows from the unified late
floor. -/
theorem LateFloor.individual {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : LateFloor n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold n ≤ graphHighCount G) :
    OrderFloor G (Erdos151.GeneralContactEstimates.individualWitnessFloor n) := by
  intro Q w
  have hle : Erdos151.GeneralContactEstimates.individualWitnessFloor n ≤
      lateFloorOrder n := by
    unfold lateFloorOrder
    exact Nat.le_max_right _ _
  exact Nat.le_trans hle (hf h4 cap stop done bad hge Q w)

/-- The one-step base order floor follows from the unified late floor. -/
theorem LateFloor.shift {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : LateFloor n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold n ≤ graphHighCount G) :
    OrderFloor G ((defaultParams n).orderFloor + 1) := by
  intro Q w
  have hle : (defaultParams n).orderFloor + 1 ≤ lateFloorOrder n := by
    unfold lateFloorOrder
    exact Nat.le_max_left _ _
  exact Nat.le_trans hle (hf h4 cap stop done bad hge Q w)

/-- The base order floor follows from the unified late floor. -/
theorem LateFloor.base {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : LateFloor n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold n ≤ graphHighCount G) :
    OrderFloor G (defaultParams n).orderFloor :=
  fun Q w =>
    Nat.le_trans (Nat.le_succ _)
      (hf.shift h4 cap stop done bad hge Q w)

/-- Generalized late-region upper bound on the high count.

At order 67 this is the `high39` conclusion `highCount G ≤ 39`; parametrically
it bounds the high count by `highCountThreshold n + 6`.  It is derived from
the individual witness floor `2C + 2` and the support bound. -/
def LateUpper (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (safeSetCap n) → NoSigning G → Complete G →
    ¬ Erdos151.General.Colourable G →
    highCountThreshold n ≤ graphHighCount G →
    graphHighCount G ≤ highCountThreshold n + 6

/-- Derive `highCount G ≤ n - 2C - 2` directly from the individual witness
floor `2C + 2` and the support bound `supportSize + highCount ≤ n`. -/
theorem highCount_le_sub_individualFloor {n : ℕ} {G : SimpleGraph (Fin n)}
    (hfloor : OrderFloor G (individualWitnessFloor n))
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (hw : ∃ Q : SimpleGraph (Fin n), Witness G Q) :
    graphHighCount G ≤ n - individualWitnessFloor n := by
  obtain ⟨Q, w⟩ := hw
  have hord : individualWitnessFloor n ≤ order Q := hfloor Q w
  have hsuppOrder : order Q ≤ supportSize G := Witness.order_le_supportSize w
  have hsupport : individualWitnessFloor n ≤ supportSize G :=
    Nat.le_trans hord hsuppOrder
  have hactive : ∀ v : Fin n, active G v → ¬ graphHigh G v :=
    fun v hv => active_not_high_of_cap h4 cap hv
  have htop : supportSize G + graphHighCount G ≤ n :=
    supportSize_add_highCount_le hactive
  omega

/-- Derive the late upper bound `highCount ≤ n - 2C - 2 ≤ h(n) + 6` from an
individual witness floor `2C + 2`, a witness, and the support bound. -/
theorem lateUpper_of_individualFloor {n : ℕ} {G : SimpleGraph (Fin n)}
    (hfloor : OrderFloor G (individualWitnessFloor n))
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (hw : ∃ Q : SimpleGraph (Fin n), Witness G Q) :
    graphHighCount G ≤ highCountThreshold n + 6 := by
  have hsub := highCount_le_sub_individualFloor hfloor h4 cap hw
  have hbridge : n - individualWitnessFloor n ≤
      highCountThreshold n + 6 := by
    unfold individualWitnessFloor highCountThreshold safeSetCap
    omega
  exact Nat.le_trans hsub hbridge

/-- Late upper bound derived from the unified late floor and a witness. -/
theorem lateUpper_of_lateFloor {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : LateFloor n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold n ≤ graphHighCount G)
    (hw : ∃ Q : SimpleGraph (Fin n), Witness G Q) :
    graphHighCount G ≤ highCountThreshold n + 6 :=
  lateUpper_of_individualFloor
    (hf.individual h4 cap stop done bad hge) h4 cap hw

/-- Package of the generalized late-region obligations. -/
structure Obligations (n : ℕ) : Prop where
  /-- The generalized late-region score ledger. -/
  ledger : LateLedger n
  /-- The generalized region-census bound. -/
  census : LateCensus n
  /-- The generalized paired-census bound. -/
  pairs : LatePairs n
  /-- The unified late-region witness order floor after `lower33`. -/
  floor : LateFloor n

/-- The late upper bound projected from the obligations and a witness. -/
theorem Obligations.upper {n : ℕ} (o : Obligations n)
    {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold n ≤ graphHighCount G)
    (hw : ∃ Q : SimpleGraph (Fin n), Witness G Q) :
    graphHighCount G ≤ highCountThreshold n + 6 :=
  lateUpper_of_lateFloor o.floor h4 cap stop done bad hge hw

/-- Every vertex predicate on `Fin n` has `gcount` at most `n`. -/
theorem gcount_le_card {n : ℕ} (A : Fin n → Prop) : gcount A ≤ n := by
  unfold gcount graphSupport
  have h := Finset.card_le_card (Finset.subset_univ (Finset.univ.filter A))
  simpa using h

/-- The generalized late ledger is always satisfied at ambient order `n`: every
witness on `Fin n` has at most `n` supported vertices. -/
theorem lateLedger_all (n : ℕ) : LateLedger n := by
  intro G h4 cap stop done Q w
  exact gcount_le_card (fun v : Fin n => ∃ y : Fin n, Q.Adj v y)

/-- The generalized late census is always satisfied: the high count is the
cardinality of a vertex predicate on `Fin n`. -/
theorem lateCensus_all (n : ℕ) : LateCensus n := by
  intro G h4 cap
  exact gcount_le_card (fun v : Fin n => graphHigh G v)

/-- The generalized late pair support bound is discharged from the corrected
cap-based active/high disjointness `active_not_high_of_cap`. -/
theorem latePairs_all (n : ℕ) : LatePairs n := by
  intro G h4 cap
  exact supportSize_add_highCount_le
    (fun v hv => active_not_high_of_cap h4 cap hv)

/-- The three basic late-region fields are discharged parametrically, so the
structured obligations reduce to the unified late floor alone. -/
theorem obligationsOfFloor {n : ℕ} (hf : LateFloor n) : Obligations n where
  ledger := lateLedger_all n
  census := lateCensus_all n
  pairs := latePairs_all n
  floor := hf

/-- Structured late-region hypothesis with an explicit parameter tuple.

The score-ledger, region-census, and paired-census fields of `Obligations`
are discharged parametrically (`lateLedger_all`, `lateCensus_all`,
`latePairs_all`), so only the unified late witness order floor and the
order-67 catalogue interface remain explicit. -/
structure Local28WithParams {n : ℕ} (_P : FactsParams n) : Prop where
  /-- The unified late-region witness order floor after `lower33`. -/
  floor : LateFloor n
  /-- The order-67 late-region interface for every order-67 catalogue. -/
  order67Local28 : n = 67 →
    ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a

/-- Project the discharged late-region obligations from a structured
late-region hypothesis. -/
theorem Local28WithParams.toObligations {n : ℕ} {P : FactsParams n}
    (l : Local28WithParams P) : Obligations n :=
  obligationsOfFloor l.floor

/-- Structured late-region hypothesis indexed by the ambient order `n`. -/
abbrev Local28 (n : ℕ) : Prop :=
  Local28WithParams (defaultParams n)

/-- At order 67 under `H 67 = 14`, the unified late floor is exactly `28`. -/
theorem lateFloorOrder_at_67 (hH : Erdos151.H 67 = 14) :
    lateFloorOrder 67 = 28 := by
  have hI := individualWitnessFloor_at_67 hH
  unfold lateFloorOrder defaultParams
  simp [hI]

/-- Project a structured order-67 late-region hypothesis to the order-67
master `Local28` hypothesis for a chosen catalogue. -/
theorem toMasterLocal28 (l : Local28 67)
    (a : Erdos151.Order67.Master.Local) :
    Erdos151.Order67.Master.Local28 a :=
  l.order67Local28 rfl a

/-- Project the whole family of order-67 master late-region hypotheses. -/
theorem toMasterLocal28Family (l : Local28 67) :
    ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a :=
  l.order67Local28 rfl

/-- Build a structured order-67 late-region hypothesis from generalized
obligations and a family of order-67 master late-region hypotheses. -/
theorem ofMasterLocal28 (obligations : Obligations 67)
    (family : ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a) : Local28 67 where
  floor := obligations.floor
  order67Local28 := fun _ => family

/-- The order-67 projection after reconstruction recovers the chosen master
late-region hypothesis. -/
theorem toMasterLocal28_ofMasterLocal28 (obligations : Obligations 67)
    (family : ∀ a : Erdos151.Order67.Master.Local,
      Erdos151.Order67.Master.Local28 a)
    (a : Erdos151.Order67.Master.Local) :
    toMasterLocal28 (ofMasterLocal28 obligations family) a = family a :=
  rfl

/-- Reconstructing from the projections recovers the structured order-67
late-region hypothesis. -/
theorem ofMasterLocal28_toMasterLocal28 (l : Local28 67) :
    ofMasterLocal28 l.toObligations (toMasterLocal28Family l) = l := by
  cases l with
  | mk floor order67Local28 => rfl

/- ## Cap-derived late-region constants and discharged basic obligations

The late-region thresholds are expressed uniformly through the actual safe-set
cap `C = safeSetCap n = H n - 1`.  At order 67 (`H 67 = 14`, `C = 13`) these
recover the fixed order-67 values `14`, `7`, `8`, and `12`. -/

/-- Region size `C + 1`; at `C = 13` this is the order-67 fourteen-set. -/
noncomputable def lateRegionSize (n : ℕ) : ℕ := safeSetCap n + 1

/-- Basic region cap `C - 6`; at `C = 13` this is `7`. -/
noncomputable def lateRegionCap (n : ℕ) : ℕ := safeSetCap n - 6

/-- Deep region cap `C - 5`; at `C = 13` this is `8`. -/
noncomputable def lateDeepCap (n : ℕ) : ℕ := safeSetCap n - 5

/-- Smallest link size in the late ledger, matching the order-67 range `8..12`. -/
def lateLinkMin : ℕ := 8

/-- Largest link size `C - 1`; at `C = 13` this is `12`. -/
noncomputable def lateLinkMax (n : ℕ) : ℕ := safeSetCap n - 1

/-- The score limit available at the late region: the unified late floor. -/
noncomputable def lateScoreLimit (n : ℕ) : ℕ := lateFloorOrder n

theorem lateRegionSize_at_67 (hH : Erdos151.H 67 = 14) :
    lateRegionSize 67 = 14 := by
  have hC := safeSetCap_at_67 hH
  unfold lateRegionSize
  omega

theorem lateRegionCap_at_67 (hH : Erdos151.H 67 = 14) :
    lateRegionCap 67 = 7 := by
  have hC := safeSetCap_at_67 hH
  unfold lateRegionCap
  omega

theorem lateDeepCap_at_67 (hH : Erdos151.H 67 = 14) :
    lateDeepCap 67 = 8 := by
  have hC := safeSetCap_at_67 hH
  unfold lateDeepCap
  omega

theorem lateLinkMax_at_67 (hH : Erdos151.H 67 = 14) :
    lateLinkMax 67 = 12 := by
  have hC := safeSetCap_at_67 hH
  unfold lateLinkMax
  omega

theorem lateScoreLimit_at_67 (hH : Erdos151.H 67 = 14) :
    lateScoreLimit 67 = 28 := by
  unfold lateScoreLimit
  exact lateFloorOrder_at_67 hH

/-- Exact order-67 specialization of the discharged pair bound. -/
theorem latePairs_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap 67)) :
    supportSize G + graphHighCount G ≤ 67 :=
  latePairs_all 67 h4 cap

/- ## Parametric region and census primitives -/

/-- Bare-free vertex set, the parametric counterpart of `Region14.BareFree`. -/
def LateBareFree {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Fin n → Prop) : Prop :=
  ∀ x y, Z x → Z y → ¬ graphBare G x y

/-- Triangle-free vertex set in an ambient graph. -/
def LateNoTriangle {n : ℕ} (G : SimpleGraph (Fin n)) (S : Fin n → Prop) : Prop :=
  ∀ i j k, S i → S j → S k → ¬ graphTri G i j k

/-- Safe-set cap restricted to a vertex set `Z`. -/
def LateRegionSafeCap {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Fin n → Prop)
    (k : ℕ) : Prop :=
  ∀ A : Fin n → Prop, (∀ x, A x → Z x) → graphSafe G A → gcount A ≤ k

/-- `lateAdd Z v` adds a single vertex to `Z`. -/
def lateAdd {n : ℕ} (Z : Fin n → Prop) (v : Fin n) : Fin n → Prop :=
  fun x => Z x ∨ x = v

/-- `lateDiff S T` removes `T` from `S`. -/
def lateDiff {n : ℕ} (S T : Fin n → Prop) : Fin n → Prop :=
  fun x => S x ∧ ¬ T x

/-- Removing one vertex from a vertex predicate. -/
def lateErase {n : ℕ} (Z : Fin n → Prop) (v : Fin n) : Fin n → Prop :=
  fun x => Z x ∧ x ≠ v

/-- `LateBareFree` is hereditary under vertex subsets. -/
theorem LateBareFree.mono {n : ℕ} {G : SimpleGraph (Fin n)} {Z W : Fin n → Prop}
    (h : LateBareFree G Z) (sub : ∀ x, W x → Z x) : LateBareFree G W :=
  fun x y hx hy b => h x y (sub x hx) (sub y hy) b

/-- A subset of a safe set is safe. -/
theorem graphSafe_subset {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Fin n → Prop}
    (sub : ∀ x, A x → B x) (h : graphSafe G B) : graphSafe G A :=
  ⟨fun x hx y hy z hz t => h.1 x (sub x hx) y (sub y hy) z (sub z hz) t,
    fun x hx y hy b => h.2 x (sub x hx) y (sub y hy) b⟩

/-- `LateRegionSafeCap` is monotone in the ambient set. -/
theorem LateRegionSafeCap.mono {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z W : Fin n → Prop} {k : ℕ} (h : LateRegionSafeCap G Z k)
    (sub : ∀ x, W x → Z x) : LateRegionSafeCap G W k :=
  fun A hA safe => h A (fun x hx => sub x (hA x hx)) safe

/-- A global safe-set cap restricts to every vertex set. -/
theorem LateRegionSafeCap.ofGraphCap {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z : Fin n → Prop} {C : ℕ} (cap : graphCap G C) :
    LateRegionSafeCap G Z C :=
  fun A _ safe => cap A safe

/-- Neighbourhood degree bound inside a region under its safe-set cap. -/
theorem LateRegionSafeCap.position {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z : Fin n → Prop} {k : ℕ} (h4 : G.CliqueFree 4)
    (cap : LateRegionSafeCap G Z k) (v : Fin n) :
    Erdos151.GeneralLocal.into G Z v ≤ k := by
  have hsub : ∀ x : Fin n, (fun y : Fin n => Z y ∧ G.Adj v y) x → Z x :=
    fun _ hx => hx.1
  have hsubAdj : ∀ x : Fin n,
      (fun y : Fin n => Z y ∧ G.Adj v y) x → G.Adj v x :=
    fun _ hx => hx.2
  have hs : graphSafe G (fun y : Fin n => Z y ∧ G.Adj v y) :=
    graphSafe_subset hsubAdj (graphSafe_neighbourhood h4 v)
  have h := cap (fun y : Fin n => Z y ∧ G.Adj v y) hsub hs
  simpa [Erdos151.GeneralLocal.into, gcount] using h

/-- Difference count identity, the parametric analogue of `Region14.split`. -/
theorem lateDiff_split {n : ℕ} {S T : Fin n → Prop}
    (sub : ∀ x, T x → S x) :
    gcount (lateDiff S T) + gcount T = gcount S :=
  (gcount_partition2 (A := lateDiff S T) (B := T) (C := S)
    (fun x hx => by
      by_cases hT : T x
      · exact Or.inr hT
      · exact Or.inl ⟨hx, hT⟩)
    (fun _ h => h.1)
    (fun x hx => sub x hx)
    (fun _ h hT => h.2 hT)).symm

/-- Adding an absent vertex increases the count by one. -/
theorem lateAdded {n : ℕ} {S : Fin n → Prop} {v : Fin n} (e : ¬ S v) :
    gcount (lateAdd S v) = gcount S + 1 := by
  have h := gcount_partition2 (A := S) (B := fun x : Fin n => x = v)
    (C := lateAdd S v)
    (fun x hx => hx)
    (fun _ hx => Or.inl hx)
    (fun x hx => Or.inr hx)
    (fun _ hx hv => e (hv ▸ hx))
  rw [h, gcount_singleton]

/-- Erasing a present vertex decreases the count by one. -/
theorem lateErase_count {n : ℕ} {Z : Fin n → Prop} {v : Fin n} (hv : Z v) :
    gcount (lateErase Z v) + 1 = gcount Z := by
  have hle := gcount_disjoint_le
    (S := lateErase Z v) (T := fun x : Fin n => x = v) (U := Z)
    (fun _ hx => hx.1)
    (fun x hx => hx ▸ hv)
    (fun _ hx hxv => hx.2 hxv)
  rw [gcount_singleton] at hle
  have hcov : gcount Z ≤ gcount (lateErase Z v) + gcount (fun x : Fin n => x = v) :=
    gcount_cover_le (S := lateErase Z v) (T := fun x : Fin n => x = v) (U := Z)
      (fun x hx => by
        by_cases hxv : x = v
        · exact Or.inr hxv
        · exact Or.inl ⟨hx, hxv⟩)
  rw [gcount_singleton] at hcov
  omega

/-- Removing two distinct present vertices decreases the count by two. -/
theorem lateErase_count_two {n : ℕ} {Z : Fin n → Prop} {x y : Fin n}
    (hx : Z x) (hy : Z y) (hxy : x ≠ y) :
    gcount (lateErase (lateErase Z x) y) + 2 = gcount Z := by
  have h1 := lateErase_count (Z := Z) hx
  have h2 := lateErase_count (Z := lateErase Z x) (v := y)
    ⟨hy, fun h => hxy h.symm⟩
  omega

/-- Number of unordered bare pairs inside `Z`. -/
noncomputable def lateBareEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (Z : Fin n → Prop) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1.val < p.2.val ∧ Z p.1 ∧ Z p.2 ∧ graphBare G p.1 p.2).card

theorem lateBareEdges_mono {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z W : Fin n → Prop} (sub : ∀ x, Z x → W x) :
    lateBareEdges G Z ≤ lateBareEdges G W := by
  unfold lateBareEdges
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, sub _ hp.2.1, sub _ hp.2.2.1, hp.2.2.2⟩

theorem lateBareEdges_eq_zero_of_bareFree {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z : Fin n → Prop} (h : LateBareFree G Z) : lateBareEdges G Z = 0 := by
  unfold lateBareEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact h p.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2

theorem lateBareFree_of_bareEdges_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z : Fin n → Prop} (h : lateBareEdges G Z = 0) : LateBareFree G Z := by
  intro x y hx hy b
  have hxy : x ≠ y := fun e => G.irrefl (e ▸ b.1)
  have hv : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  let p : Fin n × Fin n := if x.val < y.val then (x, y) else (y, x)
  have hp_lt : p.1.val < p.2.val := by
    unfold p
    by_cases hlt : x.val < y.val
    · simp [hlt]
    · simp [hlt]
      omega
  have hpZ : Z p.1 ∧ Z p.2 := by
    unfold p
    by_cases hlt : x.val < y.val <;> simp [hlt, hx, hy]
  have hpB : graphBare G p.1 p.2 := by
    unfold p
    by_cases hlt : x.val < y.val
    · simp [hlt, b]
    · simp [hlt, graphBare_symm G b]
  have hpMem : p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun q =>
      q.1.val < q.2.val ∧ Z q.1 ∧ Z q.2 ∧ graphBare G q.1 q.2 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp_lt, hpZ.1, hpZ.2, hpB⟩
  have hpos : 0 < lateBareEdges G Z := by
    unfold lateBareEdges
    exact Finset.card_pos.mpr ⟨p, hpMem⟩
  omega

/-- Removing a bare edge strictly decreases the bare-edge count. -/
theorem lateBareEdges_erase_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    {Z : Fin n → Prop} {x y : Fin n} (hx : Z x) (hy : Z y)
    (b : graphBare G x y) :
    lateBareEdges G (lateErase Z x) < lateBareEdges G Z := by
  have hxy : x ≠ y := fun e => G.irrefl (e ▸ b.1)
  let P : Fin n × Fin n → Prop := fun p =>
    p.1.val < p.2.val ∧ Z p.1 ∧ Z p.2 ∧ graphBare G p.1 p.2
  let Q : Fin n × Fin n → Prop := fun p =>
    p.1.val < p.2.val ∧ (lateErase Z x) p.1 ∧ (lateErase Z x) p.2 ∧
      graphBare G p.1 p.2
  let s := (Finset.univ : Finset (Fin n × Fin n)).filter Q
  let t := (Finset.univ : Finset (Fin n × Fin n)).filter P
  have hsub : s ⊆ t := by
    intro p hp
    simp only [s, t, Q, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1.1, hp.2.2.1.1, hp.2.2.2⟩
  have hnot : ¬ t ⊆ s := by
    intro hts
    let q : Fin n × Fin n := if x.val < y.val then (x, y) else (y, x)
    have hq_lt : q.1.val < q.2.val := by
      unfold q
      by_cases hlt : x.val < y.val
      · simp [hlt]
      · simp [hlt]
        have hv : x.val ≠ y.val := fun e => hxy (Fin.ext e)
        omega
    have hqZ : Z q.1 ∧ Z q.2 := by
      unfold q
      by_cases hlt : x.val < y.val <;> simp [hlt, hx, hy]
    have hqB : graphBare G q.1 q.2 := by
      unfold q
      by_cases hlt : x.val < y.val
      · simp [hlt, b]
      · simp [hlt, graphBare_symm G b]
    have hqP : q ∈ t := by
      simp only [t, P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq_lt, hqZ.1, hqZ.2, hqB⟩
    have hqNotQ : ¬ Q q := by
      unfold q Q
      by_cases hlt : x.val < y.val <;> simp [hlt, lateErase]
    have : q ∈ s := hts hqP
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hqNotQ this
  have hssub : s ⊂ t :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hnot (by rw [heq])⟩
  have hcard := Finset.card_lt_card hssub
  simpa [lateBareEdges, s, t, P, Q] using hcard

/-- The order-67 `Region14.missing` bound: a bare-free set under the region cap
has at most `C + 1` vertices. -/
theorem late_missing {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    (h15 : ∀ D : Fin n → Prop, gcount D = lateRegionSize n + 1 →
      lateBareEdges G D ≤ 2 →
      LateRegionSafeCap G D (lateRegionCap n) → False)
    (_h4 : G.CliqueFree 4) (free : LateBareFree G Z)
    (cap : LateRegionSafeCap G Z (lateRegionCap n)) :
    gcount Z ≤ lateRegionSize n := by
  by_contra hnot
  have hge : lateRegionSize n + 1 ≤ gcount Z := by omega
  let S : Finset (Fin n) := Finset.univ.filter Z
  have hScard : S.card = gcount Z := rfl
  obtain ⟨t, htsub, htcard⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := lateRegionSize n + 1)
      (by rw [hScard]; exact hge)
  let D : Fin n → Prop := fun x => x ∈ t
  have hDZ : ∀ x, D x → Z x := fun x hx => by
    have hxS : x ∈ S := htsub hx
    simpa [S] using hxS
  have hDcard : gcount D = lateRegionSize n + 1 := by
    rw [Erdos151.General.gcount_mem_eq_card t]
    exact htcard
  have hDfree : LateBareFree G D := free.mono hDZ
  have hDedges : lateBareEdges G D ≤ 2 := by
    have hzero := lateBareEdges_eq_zero_of_bareFree hDfree
    omega
  have hDcap : LateRegionSafeCap G D (lateRegionCap n) := cap.mono hDZ
  exact h15 D hDcard hDedges hDcap

/- ## Late pair projections and matching

These definitions mirror the two-bare-edge projection layer
(`LateMatching.lean`, `LateQuad.lean`, `LateRegionTests.lean`) on an arbitrary
`Fin n` graph.  The finite four-projection census remains an explicit
hypothesis in `LatePairCensus`; the structural matching and projection
lemmas are proved parametrically. -/

/-- A bare pair inside `Z`, the parametric `JointlyBare`. -/
def LateJointlyBare {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Fin n → Prop)
    (x y : Fin n) : Prop :=
  Z x ∧ Z y ∧ graphBare G x y

/-- At most one bare partner for each vertex of `Z`. -/
def LateMatching {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Fin n → Prop) : Prop :=
  ∀ x y z, LateJointlyBare G Z x y → LateJointlyBare G Z x z → y = z

/-- Removing two vertices from a region. -/
def lateEraseTwo {n : ℕ} (Z : Fin n → Prop) (x y : Fin n) : Fin n → Prop :=
  lateErase (lateErase Z x) y

/-- A two-vertex projection of a region has the region-minus-one size, is
bare-free, and inherits the region cap. -/
structure LateProjection {n : ℕ} (G : SimpleGraph (Fin n))
    (Z : Fin n → Prop) (x y : Fin n) : Prop where
  size : gcount (lateEraseTwo Z x y) = lateRegionSize n - 1
  clean : LateBareFree G (lateEraseTwo Z x y)
  cap : LateRegionSafeCap G (lateEraseTwo Z x y) (lateRegionCap n)

/-- The two-bare configuration with its four projections. -/
structure LateDouble (n : ℕ) (G : SimpleGraph (Fin n)) (Z : Fin n → Prop)
    (x y z w : Fin n) : Prop where
  cap : LateRegionSafeCap G Z (lateRegionCap n)
  size : gcount Z = lateRegionSize n + 1
  matchEdges : LateMatching G Z
  left : LateJointlyBare G Z x y
  right : LateJointlyBare G Z z w
  apart : x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w
  xz : LateProjection G Z x z
  xw : LateProjection G Z x w
  yz : LateProjection G Z y z
  yw : LateProjection G Z y w

/-- No two-bare configuration exists on a region, the parametric
`DisjointCase`. -/
def LateDisjointCase (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.CliqueFree 4 → ∀ Z x y z w, LateDouble n G Z x y z w → False

/-- Explicit late pair-census obligation: every capped `K₄`-free graph has no
two-bare configuration.  This is the parametric counterpart of the finite
`Region14.PairCensus` cover. -/
def LatePairCensus (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 → LateDisjointCase n G

theorem disjoint_of_census {n : ℕ} (h : LatePairCensus n)
    {G : SimpleGraph (Fin n)} (k : G.CliqueFree 4) :
    LateDisjointCase n G :=
  h k

/-- A failure of bare-freeness after erasing `v` yields a bare pair avoiding
`v`. -/
theorem lateAfter {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    {v : Fin n} (f : ¬ LateBareFree G (lateErase Z v)) :
    ∃ i j, LateJointlyBare G Z i j ∧ i ≠ v ∧ j ≠ v := by
  unfold LateBareFree at f
  have hex : ∃ i j, lateErase Z v i ∧ lateErase Z v j ∧ graphBare G i j := by
    apply Classical.byContradiction
    intro no
    apply f
    intro i j hi hj b
    exact no ⟨i, j, hi, hj, b⟩
  obtain ⟨i, j, hi, hj, b⟩ := hex
  exact ⟨i, j, ⟨hi.1, hj.1, b⟩, hi.2, hj.2⟩

/-- A non-bare-free erased region supplies a bare edge avoiding the erased
vertex. -/
private theorem lateForced {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    {x y z v w : Fin n}
    (few : lateBareEdges G Z ≤ 2)
    (p : LateJointlyBare G Z x y) (q : LateJointlyBare G Z x z) (ne : y ≠ z)
    (e : LateJointlyBare G Z v w) (vx : v ≠ x) (wx : w ≠ x) :
    v = y ∨ w = y := by
  by_cases vy : v = y
  · exact Or.inl vy
  right
  by_contra wy
  have xy : x ≠ y := fun d => G.irrefl (d ▸ p.2.2.1)
  have a := lateBareEdges_erase_lt (Z := Z) (x := y) (y := x)
    p.2.1 p.1 (graphBare_symm G p.2.2)
  have b := lateBareEdges_erase_lt (Z := lateErase Z y) (x := x) (y := z)
    ⟨q.1, xy⟩ ⟨q.2.1, ne.symm⟩ q.2.2
  have c := lateBareEdges_erase_lt
    (Z := lateErase (lateErase Z y) x) (x := v) (y := w)
    ⟨⟨e.1, vy⟩, vx⟩ ⟨⟨e.2.1, wy⟩, wx⟩ e.2.2
  omega

/-- Region matching from at most two bare edges and failure after every single
vertex deletion. -/
theorem lateMatching {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    (few : lateBareEdges G Z ≤ 2)
    (nc : ∀ i, Z i → ¬ LateBareFree G (lateErase Z i)) :
    LateMatching G Z := by
  intro i j k p q
  by_contra ne
  obtain ⟨v, w, e, vi, wi⟩ := lateAfter (nc i p.1)
  have hj := lateForced few p q ne e vi wi
  have hk := lateForced few q p (Ne.symm ne) e vi wi
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ne rfl
  · exact e.2.2.2 ⟨i, p.2.2.1, q.2.2.1⟩
  · exact e.2.2.2 ⟨i, q.2.2.1, p.2.2.1⟩
  · exact ne rfl

theorem lateTurn {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    {x y : Fin n} (b : LateJointlyBare G Z x y) :
    LateJointlyBare G Z y x :=
  ⟨b.2.1, b.1, graphBare_symm G b.2.2⟩

/-- A two-bare region projects onto a bare-free capped region of size
`lateRegionSize n - 1`. -/
theorem lateProject {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    {x y z w : Fin n}
    (d : gcount Z = lateRegionSize n + 1)
    (l : lateBareEdges G Z ≤ 2)
    (c : LateRegionSafeCap G Z (lateRegionCap n))
    (e : LateJointlyBare G Z x y) (f : LateJointlyBare G Z z w)
    (zx : z ≠ x) (wx : w ≠ x) :
    LateProjection G Z x z := by
  have gZx : Z x := e.1
  have gZz : Z z := f.1
  have gZw : Z w := f.2.1
  have zx' : z ≠ x := zx
  have a := lateErase_count (Z := Z) gZx
  have b := lateErase_count (Z := lateErase Z x) (v := z) ⟨gZz, zx'⟩
  have hlt1 := lateBareEdges_erase_lt (Z := Z) (x := x) (y := y)
    e.1 e.2.1 e.2.2
  have hlt2 := lateBareEdges_erase_lt (Z := lateErase Z x) (x := z) (y := w)
    ⟨gZz, zx'⟩ ⟨gZw, wx⟩ f.2.2
  have hzero : lateBareEdges G (lateEraseTwo Z x z) = 0 := by
    unfold lateEraseTwo
    omega
  refine ⟨?_, lateBareFree_of_bareEdges_eq_zero hzero, ?_⟩
  · unfold lateEraseTwo
    have hR : lateRegionSize n - 1 = safeSetCap n := by
      unfold lateRegionSize
      omega
    rw [hR]
    unfold lateRegionSize at d
    omega
  · exact c.mono (fun _ hx => hx.1.1)

/- ## Late ledger score tests

A direct parametric copy of the score-ledger layer in `LatePass.lean` and
`LateLimits.lean`, with the link-size window bound by the safe-set cap.  The
finite audit table itself is an explicit field of `LateLedgerTests n`, so no
unproved table is postulated as an axiom. -/

/-- A scored late-region ticket, mirroring the order-67 packed ticket fields. -/
structure LateTicket where
  need : ℕ
  give : ℕ
  b : ℕ
  h : ℕ

/-- A published score limit indexed by excess, degree code, and demand. -/
abbrev LateLimit := ℕ → ℕ → ℕ → ℕ → ℕ

/-- A limit publishes a bound for every demand above a ticket threshold. -/
def latePublish (b : LateLimit) (d : ℕ) (r : List LateTicket) : Prop :=
  ∀ t ∈ r, ∀ w, t.need ≤ w → w ≤ 9 → t.give < b (d - 8) t.b t.h w

/-- A ticket is seen by the limit. -/
def lateSeen (b : LateLimit) (d : ℕ) (t : LateTicket) : Prop :=
  t.need < b t.b (d - 8) t.h t.give

/-- Small-degree initialization condition. -/
def lateSmallOK (b : LateLimit) (d : ℕ) (r : List LateTicket) : Prop :=
  ∀ t ∈ r, 10 ≤ d → t.b < 2 → lateSeen b d t

/-- Every ticket on the row is seen. -/
def latePass (b : LateLimit) (d : ℕ) (r : List LateTicket) : Prop :=
  ∀ t ∈ r, lateSeen b d t

/-- The four limits of a late ledger, mirroring `Joint.Ledger`. -/
structure LateLedgerRows where
  small : LateLimit
  one : LateLimit
  two : LateLimit
  three : LateLimit

/-- Local score audit, mirroring `Joint.localOK`. -/
def lateLocalOK (b : LateLedgerRows) (covered : ℕ → List LateTicket → Prop)
    (d : ℕ) (r : List LateTicket) : Prop :=
  (d ≤ 9 → latePublish b.small d r) ∧
  (lateSmallOK b.small d r →
    latePublish b.one d r ∧ (latePass b.one d r →
      latePublish b.two d r ∧ (latePass b.two d r →
        latePublish b.three d r ∧ (latePass b.three d r → covered d r))))

theorem lateLocalOK.small {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hd : d ≤ 9) :
    latePublish b.small d r :=
  h.1 hd

theorem lateLocalOK.one {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hs : lateSmallOK b.small d r) :
    latePublish b.one d r :=
  (h.2 hs).1

theorem lateLocalOK.two {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hs : lateSmallOK b.small d r)
    (hone : latePass b.one d r) :
    latePublish b.two d r :=
  ((h.2 hs).2 hone).1

theorem lateLocalOK.three {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hs : lateSmallOK b.small d r)
    (hone : latePass b.one d r) (htwo : latePass b.two d r) :
    latePublish b.three d r :=
  (((h.2 hs).2 hone).2 htwo).1

theorem lateLocalOK.covered {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hs : lateSmallOK b.small d r)
    (hone : latePass b.one d r) (htwo : latePass b.two d r)
    (hthree : latePass b.three d r) : covered d r :=
  (((h.2 hs).2 hone).2 htwo).2 hthree

/-- Late ledger score tests parameterized by the ambient order `n`.  The audit
table covers the cap-derived link window `8 .. safeSetCap n - 1`; at order 67
this is exactly `8 .. 12`. -/
structure LateLedgerTests (n : ℕ) where
  rows : LateLedgerRows
  coveredPred : ℕ → List LateTicket → Prop
  audit : ∀ d, lateLinkMin ≤ d → d ≤ lateLinkMax n →
    ∀ r : List LateTicket, lateLocalOK rows coveredPred d r

theorem LateLedgerTests.local {n : ℕ} (h : LateLedgerTests n) {d : ℕ}
    (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax n)
    (r : List LateTicket) :
    lateLocalOK h.rows h.coveredPred d r :=
  h.audit d lo hi r

theorem LateLedgerTests.publish_small {n : ℕ} (h : LateLedgerTests n) {d : ℕ}
    (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax n)
    (r : List LateTicket) (hd : d ≤ 9) :
    latePublish h.rows.small d r :=
  (h.local lo hi r).small hd

theorem LateLedgerTests.publish_one {n : ℕ} (h : LateLedgerTests n) {d : ℕ}
    (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax n)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r) :
    latePublish h.rows.one d r :=
  (h.local lo hi r).one hs

theorem LateLedgerTests.publish_two {n : ℕ} (h : LateLedgerTests n) {d : ℕ}
    (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax n)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r)
    (hone : latePass h.rows.one d r) :
    latePublish h.rows.two d r :=
  (h.local lo hi r).two hs hone

theorem LateLedgerTests.publish_three {n : ℕ} (h : LateLedgerTests n) {d : ℕ}
    (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax n)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r)
    (hone : latePass h.rows.one d r) (htwo : latePass h.rows.two d r) :
    latePublish h.rows.three d r :=
  (h.local lo hi r).three hs hone htwo

theorem LateLedgerTests.covered {n : ℕ} (h : LateLedgerTests n) {d : ℕ}
    (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax n)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r)
    (hone : latePass h.rows.one d r) (htwo : latePass h.rows.two d r)
    (hthree : latePass h.rows.three d r) :
    h.coveredPred d r :=
  (h.local lo hi r).covered hs hone htwo hthree

/- ## Late region census, pairs, and projections -/

/-- A late pair trial, the parametric analogue of `Region14.Trial`. -/
structure LateTrial (n : ℕ) (G : SimpleGraph (Fin n)) (D I S : Fin n → Prop) :
    Prop where
  sub : ∀ i, S i → D i
  size : gcount S ≤ lateRegionCap n
  tf : LateNoTriangle G S
  touch : ∃ i, S i ∧ I i
  hit : ∀ T : Fin n → Prop, (∀ i, T i → D i) →
    gcount T = lateRegionCap n → LateNoTriangle G T →
    (∃ i, T i ∧ S i ∧ I i) ∨
      ∃ i j, T i ∧ T j ∧ S i ∧ S j ∧ G.Adj i j

/-- A late pair of trials over a common eligible part, the parametric
`Region14.Pair`. -/
structure LatePair (n : ℕ) (G : SimpleGraph (Fin n)) (D I S T : Fin n → Prop) :
    Prop where
  left : LateTrial n G D I S
  right : LateTrial n G D I T
  independent : ∀ i j, I i → I j → G.Adj i j → False
  few : gcount I ≤ 3
  eligible : ∀ i, I i → D i ∧
    Erdos151.GeneralLocal.into G D i ≤ lateRegionCap n - 1
  unit : ∀ i, S i → T i →
    Erdos151.GeneralLocal.into G D i ≤ lateRegionCap n - 1 ∧
      (I i → Erdos151.GeneralLocal.into G D i ≤ lateRegionCap n - 2)

/-- A panel realizes a region graph on a set `D`. -/
structure LatePanel {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Prop)
    (R : SimpleGraph (Fin (lateRegionSize n))) where
  f : Fin (lateRegionSize n) → Fin n
  inj : Function.Injective f
  ran : ∀ v, D v ↔ ∃ i, f i = v
  adj : ∀ i j, R.Adj i j ↔ G.Adj (f i) (f j)

/-- A region graph has no pair in any panel realization. -/
def LatePanelExcluded (n : ℕ) (R : SimpleGraph (Fin (lateRegionSize n))) : Prop :=
  ∀ {G : SimpleGraph (Fin n)} (D : Fin n → Prop),
    Nonempty (LatePanel G D R) → ∀ I S T : Fin n → Prop,
      LatePair n G D I S T → False

/-- No `lateRegionSize n + 1`-set with at most two bare edges survives the
region cap. -/
def LateFifteen (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.CliqueFree 4 →
    ∀ D : Fin n → Prop, gcount D = lateRegionSize n + 1 →
      lateBareEdges G D ≤ 2 → LateRegionSafeCap G D (lateRegionCap n) → False

/-- No `lateRegionSize n`-set admits a late pair. -/
def LateFourteen (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.CliqueFree 4 →
    ∀ D : Fin n → Prop, gcount D = lateRegionSize n → LateBareFree G D →
      LateRegionSafeCap G D (lateRegionCap n) →
        ∀ I S T : Fin n → Prop, LatePair n G D I S T → False

/-- Packaged region caps: the fifteen-set and fourteen-set exclusions. -/
structure LateRegionCaps (n : ℕ) (G : SimpleGraph (Fin n)) : Prop where
  fifteen : LateFifteen n G
  fourteen : LateFourteen n G

/-- Parametric census datum: a supplied region catalogue is complete for all
capped bare-free `lateRegionSize n`-sets, every catalogue member is excluded,
and the fifteen-set exclusion is supplied. -/
structure LateCensusData (n : ℕ) where
  catalogue : Set (SimpleGraph (Fin (lateRegionSize n)))
  complete : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    ∀ D : Fin n → Prop, gcount D = lateRegionSize n → LateBareFree G D →
      LateRegionSafeCap G D (lateRegionCap n) →
        ∃ R ∈ catalogue, Nonempty (LatePanel G D R)
  excluded : ∀ R ∈ catalogue, LatePanelExcluded n R
  fifteen : ∀ {G : SimpleGraph (Fin n)}, LateFifteen n G

/-- The census yields a complete region catalogue for every `G`. -/
theorem catalogue_of_census (c : LateCensusData n) {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) :
    ∀ D : Fin n → Prop, gcount D = lateRegionSize n → LateBareFree G D →
      LateRegionSafeCap G D (lateRegionCap n) →
        ∃ R ∈ c.catalogue, Nonempty (LatePanel G D R) :=
  fun D hD hfree hcap => c.complete h4 D hD hfree hcap

/-- Excluded panels imply the fourteen-set exclusion. -/
theorem LateCensusData.fourteen (c : LateCensusData n) {G : SimpleGraph (Fin n)} :
    LateFourteen n G := by
  intro h4 D hD hfree hcap I S T pr
  obtain ⟨R, hR, ⟨panel⟩⟩ := c.complete h4 D hD hfree hcap
  exact c.excluded R hR D ⟨panel⟩ I S T pr

/-- The fifteen-set exclusion from the census datum. -/
theorem LateCensusData.fifteen_exclusion (c : LateCensusData n)
    {G : SimpleGraph (Fin n)} : LateFifteen n G :=
  c.fifteen

/-- Assemble the region caps from the census datum. -/
theorem finalCaps (c : LateCensusData n) {G : SimpleGraph (Fin n)} :
    LateRegionCaps n G :=
  ⟨c.fifteen, c.fourteen⟩

/-- Parametric `Region14.fromTests`: census plus the pair census supply the
region caps. -/
theorem fromTests (c : LateCensusData n) (_p : LatePairCensus n)
    {G : SimpleGraph (Fin n)} : LateRegionCaps n G :=
  finalCaps c

/-- `LateFifteen.missing`: the order-67 `Region14.missing` bound. -/
theorem LateFifteen.missing {n : ℕ} {G : SimpleGraph (Fin n)} {Z : Fin n → Prop}
    (h : LateFifteen n G) (h4 : G.CliqueFree 4) (free : LateBareFree G Z)
    (cap : LateRegionSafeCap G Z (lateRegionCap n)) :
    gcount Z ≤ lateRegionSize n :=
  late_missing (h h4) h4 free cap

/- ## Large pivot placements -/

/-- Vertices outside the closed neighbourhood of `w`. -/
noncomputable def lateResidual {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n) : ℕ :=
  gcount (fun x : Fin n => x ≠ w ∧ ¬ G.Adj w x)

/-- The three cap-derived pivot windows, specializing at `C = 13` to the
order-67 alternatives `(18,9,8)`, `(19,10,8)`, `(19,9,9)`. -/
def LatePivotWindow (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n) : Prop :=
  let C := safeSetCap n
  (Erdos151.GeneralLower.order G = C + 5 ∧ graphDegree G w = C - 4 ∧
      lateResidual G w = C - 5) ∨
    (Erdos151.GeneralLower.order G = C + 6 ∧ graphDegree G w = C - 3 ∧
      lateResidual G w = C - 5) ∨
    (Erdos151.GeneralLower.order G = C + 6 ∧ graphDegree G w = C - 4 ∧
      lateResidual G w = C - 4)

/-- Every pivot in a late window has degree at least the region cap plus two. -/
theorem LatePivotWindow.degree {n : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n}
    (hC : 13 ≤ safeSetCap n) (h : LatePivotWindow n G w) :
    lateRegionCap n + 2 ≤ graphDegree G w := by
  unfold LatePivotWindow at h
  unfold lateRegionCap
  rcases h with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;> omega

/-- Under a positive region cap (`C ≥ 13`) a pivot window has a nonempty
residual set. -/
theorem LatePivotWindow.residual_pos {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n} (hC : 13 ≤ safeSetCap n) (h : LatePivotWindow n G w) :
    0 < lateResidual G w := by
  unfold LatePivotWindow at h
  rcases h with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩ <;> omega

/-- A placed large pivot carries its window, degree lower bound, and nonempty
residual. -/
structure LatePivotPlacement {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n) :
    Prop where
  window : LatePivotWindow n G w
  degree_lower : lateRegionCap n + 2 ≤ graphDegree G w
  residual_pos : 0 < lateResidual G w

/-- The parametric large-pivot placement supply. -/
def LateLargePivots (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    ∀ w : Fin n, LatePivotWindow n G w → LatePivotPlacement G w

/-- Every pivot window can be placed once the cap is at least `13`. -/
theorem lateLargePivots_of_cap {n : ℕ} (hC : 13 ≤ safeSetCap n) :
    LateLargePivots n := by
  intro G h4 w hw
  exact ⟨hw, LatePivotWindow.degree hC hw, LatePivotWindow.residual_pos hC hw⟩

/-- A placed pivot has degree at least the region cap plus two. -/
theorem LatePivotPlacement.degree {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n} (p : LatePivotPlacement G w) :
    lateRegionCap n + 2 ≤ graphDegree G w :=
  p.degree_lower

/-- Exact order-67 form of the cap-derived pivot window. -/
theorem latePivotWindow_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (w : Fin 67) :
    LatePivotWindow 67 G w ↔
      (Erdos151.GeneralLower.order G = 18 ∧ graphDegree G w = 9 ∧
          lateResidual G w = 8) ∨
        (Erdos151.GeneralLower.order G = 19 ∧ graphDegree G w = 10 ∧
          lateResidual G w = 8) ∨
        (Erdos151.GeneralLower.order G = 19 ∧ graphDegree G w = 9 ∧
          lateResidual G w = 9) := by
  unfold LatePivotWindow
  rw [safeSetCap_at_67 hH]

/-- Exact order-67 specialization of the large-pivot placement supply. -/
theorem lateLargePivots_at_67 (hH : Erdos151.H 67 = 14) :
    LateLargePivots 67 := by
  apply lateLargePivots_of_cap
  rw [safeSetCap_at_67 hH]

/- ## Late score and width bounds -/

/-- The late score bound is the unified late floor obligation. -/
def LateScoreBound (n : ℕ) : Prop := LateFloor n

theorem LateFloor.toScore {n : ℕ} (h : LateFloor n) : LateScoreBound n := h

theorem LateScoreBound.toFloor {n : ℕ} (h : LateScoreBound n) : LateFloor n := h

/-- Pointwise score bound obtained from a late floor and a witness. -/
theorem LateScoreBound.order_le {n : ℕ} (h : LateScoreBound n)
    {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold n ≤ graphHighCount G)
    (Q : SimpleGraph (Fin n)) (w : Witness G Q) :
    lateFloorOrder n ≤ order Q :=
  h h4 cap stop done bad hge Q w

/-- Width-contact bound under the corrected cap incidence identity. -/
theorem lateWidth_bound {n : ℕ} (hn : 67 ≤ n)
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (active : Fin n → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      widthBase n + graphMarkedExcess G active +
        2 * (∑ v : Fin n, graphPureExcess G active v) :=
  graph_width_contact_inequality G hn h4 active

/-- Induced-excess form keeping the crossing-mark term explicit. -/
theorem lateWidth_bound_induced {n : ℕ} (hn : 67 ≤ n)
    (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (active : Fin n → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      widthBase n + graphInducedExcess G active + graphCrossingMarks G active +
        2 * (∑ v : Fin n, graphPureExcess G active v) :=
  graph_width_contact_inequality_induced G hn h4 active

/-- Exact order-67 width-contact bound. -/
theorem lateWidth_bound_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (active : Fin 67 → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      1206 + graphMarkedExcess G active +
        2 * (∑ v : Fin 67, graphPureExcess G active v) :=
  graph_width_contact_inequality_at_67 hH G h4 active

/-- Exact order-67 induced width-contact bound. -/
theorem lateWidth_bound_induced_at_67 (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (active : Fin 67 → Prop) :
    graphWidth G + 2 * graphDebt G active ≤
      1206 + graphInducedExcess G active + graphCrossingMarks G active +
        2 * (∑ v : Fin 67, graphPureExcess G active v) :=
  graph_width_contact_inequality_induced_at_67 hH G h4 active

/-- The cap width coefficient is `2 * C - 8`, with exact order-67 value `18`. -/
theorem lateWidthCoeff_at_67 (hH : Erdos151.H 67 = 14) :
    capWidthCoeff 67 = 18 := by
  unfold capWidthCoeff
  rw [safeSetCap_at_67 hH]
  norm_num

/-- The width base has exact order-67 value `1206`. -/
theorem lateWidthBase_at_67 (hH : Erdos151.H 67 = 14) :
    widthBase 67 = 1206 := by
  unfold widthBase
  rw [lateWidthCoeff_at_67 hH]
  norm_num

/- ## Exact order-67 specializations of the new parametric declarations -/

theorem lateRegionSize_mem_at_67 (_hH : Erdos151.H 67 = 14) :
    lateRegionSize 67 = safeSetCap 67 + 1 := rfl

theorem lateRegionCap_at_67_eq (_hH : Erdos151.H 67 = 14) :
    lateRegionCap 67 = safeSetCap 67 - 6 := rfl

theorem gcount_le_card_at_67 (A : Fin 67 → Prop) : gcount A ≤ 67 :=
  gcount_le_card A

theorem lateBareEdges_mono_at_67 {G : SimpleGraph (Fin 67)}
    {Z W : Fin 67 → Prop} (sub : ∀ x, Z x → W x) :
    lateBareEdges G Z ≤ lateBareEdges G W :=
  lateBareEdges_mono sub

theorem lateDiff_split_at_67 {S T : Fin 67 → Prop} (sub : ∀ x, T x → S x) :
    gcount (lateDiff S T) + gcount T = gcount S :=
  lateDiff_split sub

theorem lateAdded_at_67 {S : Fin 67 → Prop} {v : Fin 67} (e : ¬ S v) :
    gcount (lateAdd S v) = gcount S + 1 :=
  lateAdded e

theorem lateErase_count_at_67 {Z : Fin 67 → Prop} {v : Fin 67} (hv : Z v) :
    gcount (lateErase Z v) + 1 = gcount Z :=
  lateErase_count hv

theorem lateErase_count_two_at_67 {Z : Fin 67 → Prop} {x y : Fin 67}
    (hx : Z x) (hy : Z y) (hxy : x ≠ y) :
    gcount (lateErase (lateErase Z x) y) + 2 = gcount Z :=
  lateErase_count_two hx hy hxy

theorem late_missing_at_67 {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    (h15 : ∀ D : Fin 67 → Prop, gcount D = lateRegionSize 67 + 1 →
      lateBareEdges G D ≤ 2 →
      LateRegionSafeCap G D (lateRegionCap 67) → False)
    (h4 : G.CliqueFree 4) (free : LateBareFree G Z)
    (cap : LateRegionSafeCap G Z (lateRegionCap 67)) :
    gcount Z ≤ lateRegionSize 67 :=
  late_missing h15 h4 free cap

theorem lateAfter_at_67 {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop} {v : Fin 67}
    (f : ¬ LateBareFree G (lateErase Z v)) :
    ∃ i j, LateJointlyBare G Z i j ∧ i ≠ v ∧ j ≠ v :=
  lateAfter f

theorem lateMatching_at_67 {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    (few : lateBareEdges G Z ≤ 2)
    (nc : ∀ i, Z i → ¬ LateBareFree G (lateErase Z i)) :
    LateMatching G Z :=
  lateMatching few nc

theorem lateTurn_at_67 {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    {x y : Fin 67} (b : LateJointlyBare G Z x y) :
    LateJointlyBare G Z y x :=
  lateTurn b

theorem lateProject_at_67 {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    {x y z w : Fin 67}
    (d : gcount Z = lateRegionSize 67 + 1)
    (l : lateBareEdges G Z ≤ 2)
    (c : LateRegionSafeCap G Z (lateRegionCap 67))
    (e : LateJointlyBare G Z x y) (f : LateJointlyBare G Z z w)
    (zx : z ≠ x) (wx : w ≠ x) :
    LateProjection G Z x z :=
  lateProject d l c e f zx wx

theorem catalogue_of_census_at_67 (c : LateCensusData 67)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) :
    ∀ D : Fin 67 → Prop, gcount D = lateRegionSize 67 → LateBareFree G D →
      LateRegionSafeCap G D (lateRegionCap 67) →
        ∃ R ∈ c.catalogue, Nonempty (LatePanel G D R) :=
  catalogue_of_census c h4

theorem LateCensusData.fourteen_at_67 (c : LateCensusData 67)
    {G : SimpleGraph (Fin 67)} : LateFourteen 67 G :=
  c.fourteen

theorem finalCaps_at_67 (c : LateCensusData 67) {G : SimpleGraph (Fin 67)} :
    LateRegionCaps 67 G :=
  finalCaps c

theorem fromTests_at_67 (c : LateCensusData 67) (p : LatePairCensus 67)
    {G : SimpleGraph (Fin 67)} : LateRegionCaps 67 G :=
  fromTests c p

theorem LateFifteen.missing_at_67 {G : SimpleGraph (Fin 67)} {Z : Fin 67 → Prop}
    (h : LateFifteen 67 G) (h4 : G.CliqueFree 4) (free : LateBareFree G Z)
    (cap : LateRegionSafeCap G Z (lateRegionCap 67)) :
    gcount Z ≤ lateRegionSize 67 :=
  h.missing h4 free cap

theorem LatePivotWindow.degree_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)} {w : Fin 67}
    (h : LatePivotWindow 67 G w) :
    lateRegionCap 67 + 2 ≤ graphDegree G w := by
  have hC : 13 ≤ safeSetCap 67 := by
    rw [safeSetCap_at_67 hH]
  exact LatePivotWindow.degree hC h

theorem LatePivotWindow.residual_pos_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)} {w : Fin 67} (h : LatePivotWindow 67 G w) :
    0 < lateResidual G w := by
  apply LatePivotWindow.residual_pos _ h
  rw [safeSetCap_at_67 hH]

theorem LatePivotPlacement.degree_at_67 {G : SimpleGraph (Fin 67)} {w : Fin 67}
    (p : LatePivotPlacement G w) :
    lateRegionCap 67 + 2 ≤ graphDegree G w :=
  p.degree

theorem LateScoreBound.order_le_at_67 (hH : Erdos151.H 67 = 14)
    (h : LateScoreBound 67) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap 67))
    (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold 67 ≤ graphHighCount G)
    (Q : SimpleGraph (Fin 67)) (w : Witness G Q) :
    28 ≤ order Q := by
  have hle := h.order_le h4 cap stop done bad hge Q w
  rwa [lateFloorOrder_at_67 hH] at hle

/-- At order 67 the unified late floor gives the `OrderFloor G 28` obligation. -/
theorem LateFloor.order_at_67 (hH : Erdos151.H 67 = 14)
    (hf : LateFloor 67) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap 67))
    (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold 67 ≤ graphHighCount G) :
    OrderFloor G 28 := by
  have h := hf h4 cap stop done bad hge
  simpa [lateFloorOrder_at_67 hH] using h

/-- At order 67 the unified late floor and a witness give the upper bound `39`. -/
theorem lateUpper_at_67 (hH : Erdos151.H 67 = 14)
    (hf : LateFloor 67) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap 67))
    (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Erdos151.General.Colourable G)
    (hge : highCountThreshold 67 ≤ graphHighCount G)
    (hw : ∃ Q : SimpleGraph (Fin 67), Witness G Q) :
    graphHighCount G ≤ 39 := by
  have h := lateUpper_of_lateFloor hf h4 cap stop done bad hge hw
  have h33 : highCountThreshold 67 = 33 := by
    unfold highCountThreshold safeSetCap
    have hH' := hH
    omega
  omega

theorem graphSafe_subset_at_67 {G : SimpleGraph (Fin 67)}
    {A B : Fin 67 → Prop} (sub : ∀ x, A x → B x) (h : graphSafe G B) :
    graphSafe G A :=
  graphSafe_subset sub h

theorem LateBareFree.mono_at_67 {G : SimpleGraph (Fin 67)}
    {Z W : Fin 67 → Prop} (h : LateBareFree G Z) (sub : ∀ x, W x → Z x) :
    LateBareFree G W :=
  h.mono sub

theorem LateRegionSafeCap.mono_at_67 {G : SimpleGraph (Fin 67)}
    {Z W : Fin 67 → Prop} {k : ℕ} (h : LateRegionSafeCap G Z k)
    (sub : ∀ x, W x → Z x) : LateRegionSafeCap G W k :=
  h.mono sub

theorem LateRegionSafeCap.ofGraphCap_at_67 {G : SimpleGraph (Fin 67)}
    {Z : Fin 67 → Prop} {C : ℕ} (cap : graphCap G C) :
    LateRegionSafeCap G Z C :=
  LateRegionSafeCap.ofGraphCap cap

theorem LateRegionSafeCap.position_at_67 {G : SimpleGraph (Fin 67)}
    {Z : Fin 67 → Prop} {k : ℕ} (h4 : G.CliqueFree 4)
    (cap : LateRegionSafeCap G Z k) (v : Fin 67) :
    Erdos151.GeneralLocal.into G Z v ≤ k :=
  LateRegionSafeCap.position h4 cap v

theorem lateBareEdges_eq_zero_of_bareFree_at_67 {G : SimpleGraph (Fin 67)}
    {Z : Fin 67 → Prop} (h : LateBareFree G Z) :
    lateBareEdges G Z = 0 :=
  lateBareEdges_eq_zero_of_bareFree h

theorem lateBareFree_of_bareEdges_eq_zero_at_67 {G : SimpleGraph (Fin 67)}
    {Z : Fin 67 → Prop} (h : lateBareEdges G Z = 0) : LateBareFree G Z :=
  lateBareFree_of_bareEdges_eq_zero h

theorem lateBareEdges_erase_lt_at_67 {G : SimpleGraph (Fin 67)}
    {Z : Fin 67 → Prop} {x y : Fin 67} (hx : Z x) (hy : Z y)
    (b : graphBare G x y) :
    lateBareEdges G (lateErase Z x) < lateBareEdges G Z :=
  lateBareEdges_erase_lt hx hy b

theorem obligationsOfFloor_at_67 (hf : LateFloor 67) : Obligations 67 :=
  obligationsOfFloor hf

theorem lateLargePivots_of_cap_at_67 (hH : Erdos151.H 67 = 14) :
    LateLargePivots 67 := by
  apply lateLargePivots_of_cap
  rw [safeSetCap_at_67 hH]

theorem disjoint_of_census_at_67 (h : LatePairCensus 67)
    {G : SimpleGraph (Fin 67)} (k : G.CliqueFree 4) :
    LateDisjointCase 67 G :=
  disjoint_of_census h k

theorem LateCensusData.fifteen_exclusion_at_67 (c : LateCensusData 67)
    {G : SimpleGraph (Fin 67)} : LateFifteen 67 G :=
  c.fifteen_exclusion

theorem LateLedgerTests.publish_small_at_67 (h : LateLedgerTests 67)
    {d : ℕ} (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax 67)
    (r : List LateTicket) (hd : d ≤ 9) :
    latePublish h.rows.small d r :=
  h.publish_small lo hi r hd

theorem LateLedgerTests.publish_one_at_67 (h : LateLedgerTests 67)
    {d : ℕ} (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax 67)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r) :
    latePublish h.rows.one d r :=
  h.publish_one lo hi r hs

theorem LateLedgerTests.publish_two_at_67 (h : LateLedgerTests 67)
    {d : ℕ} (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax 67)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r)
    (hone : latePass h.rows.one d r) :
    latePublish h.rows.two d r :=
  h.publish_two lo hi r hs hone

theorem LateLedgerTests.publish_three_at_67 (h : LateLedgerTests 67)
    {d : ℕ} (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax 67)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r)
    (hone : latePass h.rows.one d r) (htwo : latePass h.rows.two d r) :
    latePublish h.rows.three d r :=
  h.publish_three lo hi r hs hone htwo

theorem LateLedgerTests.covered_at_67 (h : LateLedgerTests 67)
    {d : ℕ} (lo : lateLinkMin ≤ d) (hi : d ≤ lateLinkMax 67)
    (r : List LateTicket) (hs : lateSmallOK h.rows.small d r)
    (hone : latePass h.rows.one d r) (htwo : latePass h.rows.two d r)
    (hthree : latePass h.rows.three d r) :
    h.coveredPred d r :=
  h.covered lo hi r hs hone htwo hthree

theorem lateLocalOK.small_at_67 {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hd : d ≤ 9) :
    latePublish b.small d r :=
  h.small hd

theorem lateLocalOK.covered_at_67 {b : LateLedgerRows}
    {covered : ℕ → List LateTicket → Prop} {d : ℕ} {r : List LateTicket}
    (h : lateLocalOK b covered d r) (hs : lateSmallOK b.small d r)
    (hone : latePass b.one d r) (htwo : latePass b.two d r)
    (hthree : latePass b.three d r) : covered d r :=
  h.covered hs hone htwo hthree

end Erdos151.GeneralLocal28
