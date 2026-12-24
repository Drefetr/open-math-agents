import GeneralLower
import order67_lean.master.Local
import order67_lean.master.Room
import order67_lean.adapters.Graph

/-! # Structured parametric local hypothesis

This module packages the local-density and comparison obligations used by the
general lower-layer argument into a structured `GeneralLocal.Local n` object,
mirroring the treatment of `GeneralLower.Lower n`.

The structural data is graph-level and consists of:

* `pathContact`, the per-ambient-graph path-rank contact datum, from which the
  derived `Local.pathCertificate : PathRankCatalogue n` is constructed;
* `roomContact`, the per-ambient-graph room/order-floor contact datum, from
  which the derived `Local.roomCertificate : RoomCatalogue n` is constructed;
* `prices : LocalPriceTests n`, the local price tests on capped hosts;
* `order67Local : n = 67 → Master.Local`, the order-67 catalogue interface.

Each graph-level contact datum records the witness-contact degree/order
portion (discharged from `witnessDegree`, `twelve_of_witness`, and the graph
cap) together with the residual local comparison estimate.  The catalogue
structures `PathRankCatalogue n` and `RoomCatalogue n` are thin derived
certificates constructed from such graph-level contact families.  At order 67
both contact families, and hence both catalogues and a complete `Local 67`,
are constructed unconditionally from an order-67 `Master.Local` catalogue under
`H 67 = 14` (`pathRankCatalogue_at_67`, `roomCatalogue_at_67`,
`local_at_67_ofMaster`).  For arbitrary `n` the residual graph contact data
remains explicit and auditable.

The five former explicit fields are discharged parametrically in this module:
`rank` and `fixedFloor` from the derived certificates through the parametric
`pathRank` and `roomFloor` theorems, and `largeFloor`, `omittedGain`, and
`transfer` from `prices` (using the ported live-deletion energy argument for
`proper_gain_of_tests`).  The support-floor comparison, path-floor transfer,
witness existence, and skipped-middle transfer are also parametric.

At `n = 67` the translations `toMasterLocal` and `ofMasterLocal` identify
`GeneralLocal.Local 67` with `Master.Local` together with an explicit package of
generalized local obligations and local price tests.  The round-trip lemmas are
proved without `sorry`.
-/

namespace Erdos151.GeneralLocal

open Classical
open Erdos151.GeneralLower
open Erdos151.GeneralContactEstimates

/-- Generalized local-density and comparison obligations at ambient order `n`. -/
abbrev Obligations (n : ℕ) : Prop :=
  GeneralLower.Local (GeneralLower.defaultParams n)

/-- Structured local hypothesis with an explicit parameter tuple. -/
structure LocalWithParams {n : ℕ} (P : FactsParams n) where
  /-- The generalized local-density and comparison obligations. -/
  density : GeneralLower.Local P
  /-- The order-67 local-catalogue interface, vacuous away from `n = 67`. -/
  order67Local : n = 67 → Erdos151.Order67.Master.Local

/- ## Discharged small density sub-obligations

The following lemmas generalize small density ingredients from
`order67_lean/lowerdensity/` without the full local census.  They are
parametric in the ambient order `n` and specialize exactly at `n = 67`. -/

/-- Parametric excess comparison (the `Lower33.exc_le` density obligation):
the excess of any witness is at most the excess of the marked active-support
graph `J G`.  This is the `GeneralLocal` presentation of the obligation
discharged in `GeneralLower.exc_le`. -/
theorem exc_le {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) :
    exc Q ≤ exc (J G) :=
  GeneralLower.exc_le h4 w

/-- Parametric path-floor transfer (the `LowerDensity.pathFloor` density
bound): under the order floor `27`, the rank bound
`(26, 31, 18, 64, 102)`, and witness order at most `31`, parity forces excess
at least `18`. -/
theorem pathFloor {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (w : Witness G Q) (small : order Q ≤ 31) :
    18 ≤ exc Q := by
  have even := even_exc Q
  by_contra h
  have lo : 27 ≤ order Q := fl Q w
  have h16 : exc Q ≤ 16 := by omega
  have ri := rank Q w (by omega) small (by omega : exc Q ≤ (18 : ℤ))
  omega

/-- Strictness/parity density floors (the `LowerDensity.floors` density
bound): a strict density inequality together with even excess yields the
`14, 16, 18, 20` excess floors at orders `24, 28, 32, 36`. -/
theorem densityFloors {n : ℕ} (Q : SimpleGraph (Fin n))
    (strict : (order Q : ℤ) < 2 * exc Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q ∧
      (28 ≤ order Q → 16 ≤ exc Q) ∧
      (32 ≤ order Q → 18 ≤ exc Q) ∧
      (36 ≤ order Q → 20 ≤ exc Q) := by
  have even := even_exc Q
  omega

/-- The marked active-support graph `J G` has order equal to `supportSize G`. -/
theorem order_J {n : ℕ} (G : SimpleGraph (Fin n)) :
    order (J G) = supportSize G := by
  unfold order supportSize
  apply congrArg gcount
  funext v
  apply propext
  exact support_J_iff_active v

/-- Strictness-to-floor transfer (the `LowerDensity.fourteen` obligation):
strict density on every witness together with the order floor `27` yields the
individual excess floor `14 ≤ exc Q`. -/
theorem individual14 {n : ℕ} {G : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27)
    (strict : ∀ Q : SimpleGraph (Fin n), Witness G Q →
      (order Q : Int) < 2 * exc Q) :
    ∀ Q : SimpleGraph (Fin n), Witness G Q → 14 ≤ exc Q := by
  intro Q w
  have lo : 24 ≤ order Q := by
    have := fl Q w
    omega
  exact (densityFloors Q (strict Q w) lo).1

/-- Strictness/parity transfer (the `LowerDensity.atLeast18` /
`Lower33.atLeast18` obligation): under the order floor `27` and the comparison
rank bound `(26, 31, 18, 64, 102)`, a strict density bound on the active-support
graph `J G` transfers through `exc_le`, `pathFloor`, `densityFloors`, and
parity to `18 ≤ exc (J G)`. -/
theorem atLeast18 {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (w : Witness G Q)
    (strict : (supportSize G : Int) < 2 * exc (J G)) :
    18 ≤ exc (J G) := by
  have hstrictJ : (order (J G) : Int) < 2 * exc (J G) := by
    rwa [order_J G]
  have hlo : 27 ≤ order Q := fl Q w
  have hsize : order Q ≤ supportSize G := Witness.order_le_supportSize w
  have h24 : 24 ≤ order (J G) := by
    rw [order_J G]
    omega
  have floorsJ := densityFloors (J G) hstrictJ h24
  have hlow : 14 ≤ exc (J G) := floorsJ.1
  by_contra hnot
  have heven := even_exc (J G)
  have hle : exc (J G) ≤ 16 := by omega
  have hsizeInt : (supportSize G : Int) ≤ 31 := by omega
  have hsizeLe : supportSize G ≤ 31 := by omega
  have hsmall : order Q ≤ 31 := Nat.le_trans hsize hsizeLe
  have h18 := pathFloor fl rank w hsmall
  have hleQ := exc_le h4 w
  omega

/-- Large-order density tests, the parametric counterpart of the
`LowerDensity.LargeTests` obligation used by `individual18`: on witnesses with
order at least `32` and excess at most `16`, strict density is available (in
the order-67 proof this is supplied by the local price tests and
`LowerDensity.individual`). -/
def LargeTests {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → 32 ≤ order Q → exc Q ≤ 16 →
    (order Q : Int) < 2 * exc Q

/-- Parametric individual-witness excess floor (the `LowerDensity.individual18`
obligation): under the order floor `27` and comparison rank bound
`(26, 31, 18, 64, 102)`, small witnesses (`order Q ≤ 31`) use `pathFloor`,
while large witnesses combine the strictness test `LargeTests` with
`densityFloors` (or parity when the excess already exceeds `16`) to reach
`18 ≤ exc Q`. -/
theorem individual18 {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (large : LargeTests G)
    (w : Witness G Q) :
    18 ≤ exc Q := by
  by_cases sm : order Q ≤ 31
  · exact pathFloor fl rank w sm
  have h32 : 32 ≤ order Q := by omega
  by_cases h16 : exc Q ≤ 16
  · have strict : (order Q : Int) < 2 * exc Q := large Q w h32 h16
    have lo24 : 24 ≤ order Q := by
      have := fl Q w
      omega
    exact (densityFloors Q strict lo24).2.2.1 h32
  · have even := even_exc Q
    omega

/-- Exact order-67 specialization of the path-floor transfer with the
order-67 constants `26, 31, 18, 64, 102`. -/
theorem pathFloor_at_67 {G Q : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (w : Witness G Q) (small : order Q ≤ 31) :
    18 ≤ exc Q :=
  pathFloor fl rank w small

/-- Exact order-67 specialization of the strictness-to-floor transfer. -/
theorem individual14_at_67 {G : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27)
    (strict : ∀ Q : SimpleGraph (Fin 67), Witness G Q →
      (order Q : Int) < 2 * exc Q) :
    ∀ Q : SimpleGraph (Fin 67), Witness G Q → 14 ≤ exc Q :=
  individual14 fl strict

/-- Exact order-67 specialization of the strictness/parity transfer with the
order-67 constants `26, 31, 18, 64, 102`. -/
theorem atLeast18_at_67 {G Q : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (w : Witness G Q)
    (strict : (supportSize G : Int) < 2 * exc (J G)) :
    18 ≤ exc (J G) :=
  atLeast18 h4 fl rank w strict

/-- Exact order-67 specialization of the individual-witness excess floor with
the order-67 constants `26, 31, 18, 64, 102`. -/
theorem individual18_at_67 {G Q : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (large : LargeTests G)
    (w : Witness G Q) :
    18 ≤ exc Q :=
  individual18 fl rank large w

/-- Exact order-67 specialization of the strictness/parity density floors. -/
theorem densityFloors_at_67 (Q : SimpleGraph (Fin 67))
    (strict : (order Q : ℤ) < 2 * exc Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q ∧
      (28 ≤ order Q → 16 ≤ exc Q) ∧
      (32 ≤ order Q → 18 ≤ exc Q) ∧
      (36 ≤ order Q → 20 ≤ exc Q) :=
  densityFloors Q strict lo

/- ## Parametric price tests and remaining density/price obligations

The following declarations generalize the remaining order-67 density/price
sub-obligations from `order67_lean/lowerdensity/Density.lean`,
`order67_lean/lowerdensity/Main.lean`, and
`order67_lean/master/Lower.lean`.  The general local price census is not
assumed globally: its consequences are exposed explicitly in `PriceTests` /
`LocalTests`, and the omitted-active-vertex gain in `ProperGain`.  Thus the
four parametric transfers remain conditional and auditable, and compose with
the already-parametric `exc_le`, `pathFloor`, `densityFloors`, `individual14`,
`atLeast18`, `order_J`, and `individual18`. -/

/-- Parametric price tests for a witness graph `Q`, mirroring
`LowerDensity.PriceTests`.  The two fields are the order-67 consequences of
the local price census used by the strictness argument: the weak numerical
price inequality and the small-order non-equality of order `2 * exc`. -/
structure PriceTests {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop where
  weak : 760 * (order Q : ℤ) ≤ 1524 * exc Q
  ne_of_small : order Q ≤ 37 → (order Q : ℤ) ≠ 2 * exc Q

/-- Parametric `LowerDensity.LocalTests`: price tests on every witness of `G`. -/
def LocalTests {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → PriceTests Q

/- ### Early contact-sum primitives

The path-rank and room contact definitions below occur before the module's
general ambient-sum API, so they carry their own small sum/weight primitives.
They agree definitionally with the later `total`/`keep`/`weight` layer. -/

section ContactPrelude

open scoped BigOperators

/-- Finite ambient sum (early copy used by the path-rank/room contact data). -/
noncomputable def contactTotal {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  ∑ v : Fin n, f v

/-- Conditional integer contribution (early copy). -/
noncomputable def contactKeep (P : Prop) (a : ℤ) : ℤ :=
  if P then a else 0

/-- Support predicate (early copy). -/
def contactSupport {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ y : Fin n, Q.Adj v y

/-- Witness weight `degree - 8` on support (early copy). -/
noncomputable def contactWeight {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) : ℤ :=
  (graphDegree Q v : ℤ) - 8 * contactKeep (contactSupport Q v) 1

/-- Restriction of a graph to a vertex predicate (early copy). -/
def contactRestrict {n : ℕ} (Q : SimpleGraph (Fin n)) (S : Fin n → Prop) :
    SimpleGraph (Fin n) where
  Adj x y := Q.Adj x y ∧ S x ∧ S y
  symm.symm := by
    rintro x y ⟨h, hx, hy⟩
    exact ⟨Q.adj_symm h, hy, hx⟩
  loopless.irrefl := fun x h => Q.irrefl h.1

theorem contactTotal_congr {n : ℕ} {f g : Fin n → ℤ} (h : ∀ x, f x = g x) :
    contactTotal f = contactTotal g :=
  Finset.sum_congr rfl fun x _ => h x

theorem contactTotal_le {n : ℕ} {f g : Fin n → ℤ} (h : ∀ x, f x ≤ g x) :
    contactTotal f ≤ contactTotal g :=
  Finset.sum_le_sum fun x _ => h x

theorem contactTotal_zero {n : ℕ} : contactTotal (fun _ : Fin n => 0) = 0 := by
  simp [contactTotal]

theorem contactTotal_add {n : ℕ} (f g : Fin n → ℤ) :
    contactTotal (fun x => f x + g x) = contactTotal f + contactTotal g := by
  simp [contactTotal, Finset.sum_add_distrib]

theorem contactTotal_sub {n : ℕ} (f g : Fin n → ℤ) :
    contactTotal (fun x => f x - g x) = contactTotal f - contactTotal g := by
  simp [contactTotal, Finset.sum_sub_distrib]

theorem contactTotal_mul {n : ℕ} (k : ℤ) (f : Fin n → ℤ) :
    contactTotal (fun x => k * f x) = k * contactTotal f := by
  simp [contactTotal, Finset.mul_sum]

theorem contactTotal_transpose {n : ℕ} (f : Fin n → Fin n → ℤ) :
    contactTotal (fun x => contactTotal (fun y => f x y)) =
      contactTotal (fun y => contactTotal (fun x => f x y)) := by
  unfold contactTotal
  exact Finset.sum_comm

theorem contactTotal_keep {n : ℕ} (S : Fin n → Prop) (a : ℤ) :
    contactTotal (fun v => contactKeep (S v) a) = (gcount S : ℤ) * a := by
  unfold contactTotal contactKeep gcount graphSupport
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, mul_comm]

theorem contactTotal_indicator {n : ℕ} (S : Fin n → Prop) :
    contactTotal (fun v => contactKeep (S v) 1) = (gcount S : ℤ) := by
  rw [contactTotal_keep]
  simp

theorem contactSum_weight {n : ℕ} {Q : SimpleGraph (Fin n)} :
    contactTotal (fun v => contactWeight Q v) = exc Q := by
  have hord : contactTotal (fun v => contactKeep (contactSupport Q v) 1) =
      (order Q : ℤ) := by
    rw [contactTotal_indicator]
    rfl
  unfold contactTotal contactWeight exc twice
  rw [Finset.sum_sub_distrib]
  have hmul : (∑ v : Fin n, (8 : ℤ) * contactKeep (contactSupport Q v) 1) =
      8 * (∑ v : Fin n, contactKeep (contactSupport Q v) 1) := by
    rw [Finset.mul_sum]
  rw [hmul]
  have hsum : (∑ v : Fin n, contactKeep (contactSupport Q v) 1) = (order Q : ℤ) := by
    simpa [contactTotal] using hord
  rw [hsum]

end ContactPrelude

/- ## Parametric path-rank contact prices

The order-67 path-rank inequality `64 * order Q ≤ 102 * exc Q`
(`PathRank.Endpoints.endpoints`) comes from a vertex-indexed contact-price
argument: a symmetric pair charge (`PathRank.tax`) cancels in total, while the
local endpoint bounds (`PathRank.Endpoints.lower`) bound each vertex's net
contact by its witness weight.  The definitions below isolate that parametric
decomposition.  The graph-level residual is the family of local contact prices;
summing them yields the path-rank inequality for every ambient order `n`. -/

/-- Weighted neighbour sum used by the path-rank contact price. -/
noncomputable def contactNeighbours {n : ℕ} (Q : SimpleGraph (Fin n))
    (charge : Fin n → Fin n → ℤ) (v : Fin n) : ℤ :=
  contactTotal (fun w => contactKeep (Q.Adj v w) (charge v w))

/-- Antisymmetric pair charges cancel in the total contact sum. -/
theorem total_contactNeighbours_eq_zero {n : ℕ} {Q : SimpleGraph (Fin n)}
    (charge : Fin n → Fin n → ℤ)
    (antisymm : ∀ v w : Fin n, Q.Adj v w → charge v w + charge w v = 0) :
    contactTotal (fun v => contactNeighbours Q charge v) = 0 := by
  let f : Fin n → Fin n → ℤ :=
    fun v w => contactKeep (Q.Adj v w) (charge v w)
  have anti (v w : Fin n) : f v w + f w v = 0 := by
    by_cases e : Q.Adj v w
    · simp only [f, contactKeep, e, Q.adj_symm e, if_true]
      exact antisymm v w e
    · have ne : ¬ Q.Adj w v := fun h => e (Q.adj_symm h)
      simp [f, contactKeep, e, ne]
  have hpoint (v : Fin n) :
      contactTotal (f v) + contactTotal (fun w => f w v) = 0 := by
    rw [← contactTotal_add]
    have hzero : (fun w => f v w + f w v) = fun _ : Fin n => (0 : ℤ) := by
      funext w
      exact anti v w
    rw [hzero, contactTotal_zero]
  have zero : contactTotal (fun v => contactTotal (f v)) +
      contactTotal (fun w => contactTotal (fun v => f v w)) = 0 := by
    rw [← contactTotal_add]
    have hzero : (fun v : Fin n => contactTotal (f v) +
        contactTotal (fun w => f w v)) = fun _ : Fin n => (0 : ℤ) := by
      funext v
      exact hpoint v
    rw [hzero, contactTotal_zero]
  have hB := (contactTotal_transpose f).symm
  rw [hB] at zero
  change contactTotal (fun v => contactTotal (f v)) = 0
  linarith

/-- Vertex-indexed path-rank contact prices together with the local endpoint
bounds.  The only global condition is zero total contact sum. -/
structure PathRankPriceData (n : ℕ) (Q : SimpleGraph (Fin n))
    (orderCoeff excessCoeff : ℕ) where
  net : Fin n → ℤ
  net_sum_zero : contactTotal net = 0
  local_bound : ∀ v : Fin n,
    (orderCoeff : ℤ) * contactKeep (contactSupport Q v) 1 -
        (excessCoeff : ℤ) * contactWeight Q v ≤ net v

namespace PathRankPriceData

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {co ec : ℕ}

/-- The sum of the local contact bounds gives the path-rank inequality. -/
theorem rankBound (p : PathRankPriceData n Q co ec) :
    (co : ℤ) * (order Q : ℤ) ≤ (ec : ℤ) * exc Q := by
  have hle := contactTotal_le p.local_bound
  have hL : contactTotal (fun v : Fin n =>
      (co : ℤ) * contactKeep (contactSupport Q v) 1 -
        (ec : ℤ) * contactWeight Q v) =
      (co : ℤ) * (order Q : ℤ) - (ec : ℤ) * exc Q := by
    rw [contactTotal_sub, contactTotal_mul, contactTotal_mul,
      contactTotal_indicator, contactSum_weight]
    rfl
  rw [hL, p.net_sum_zero] at hle
  omega

/-- Build vertex-indexed contact prices from a path-rank inequality by placing
the total slack on a single vertex. -/
noncomputable def ofRank (h : (co : ℤ) * (order Q : ℤ) ≤ (ec : ℤ) * exc Q) :
    PathRankPriceData n Q co ec := by
  classical
  let L : Fin n → ℤ := fun v =>
    (co : ℤ) * contactKeep (contactSupport Q v) 1 -
      (ec : ℤ) * contactWeight Q v
  have hsumL : contactTotal L =
      (co : ℤ) * (order Q : ℤ) - (ec : ℤ) * exc Q := by
    unfold L
    rw [contactTotal_sub]
    congr 1
    · rw [contactTotal_mul, contactTotal_indicator]
      rfl
    · rw [contactTotal_mul, contactSum_weight]
  by_cases hn : Nonempty (Fin n)
  · let v0 : Fin n := Classical.choice hn
    let slack : ℤ := (ec : ℤ) * exc Q - (co : ℤ) * (order Q : ℤ)
    have hslack : 0 ≤ slack := by unfold slack; omega
    let net : Fin n → ℤ := fun v => if v = v0 then L v + slack else L v
    have hsingle : contactTotal (fun v : Fin n => if v = v0 then slack else 0) =
        slack := by
      unfold contactTotal
      rw [Finset.sum_eq_single v0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ v0)).elim
    refine ⟨net, ?_, ?_⟩
    · have hsplit : net = fun v : Fin n =>
          L v + (if v = v0 then slack else 0) := by
        funext v
        by_cases hv : v = v0 <;> simp [net, hv]
      rw [hsplit, contactTotal_add, hsumL, hsingle]
      unfold slack
      ring
    · intro v
      by_cases hv : v = v0
      · simp only [net, hv, if_true]
        linarith [hslack]
      · simp only [net, hv, if_false]
        exact le_rfl
  · have hn0 : n = 0 := by
      by_contra hpos
      exact hn ⟨⟨0, Nat.pos_of_ne_zero hpos⟩⟩
    subst n
    refine ⟨L, ?_, fun v => le_rfl⟩
    simp [contactTotal]

end PathRankPriceData

/-- Path-rank contact prices in pair-charge form: an antisymmetric charge on
the witness edges with the local endpoint lower bounds. -/
structure PathRankChargeContact (n : ℕ) (Q : SimpleGraph (Fin n))
    (orderCoeff excessCoeff : ℕ) where
  charge : Fin n → Fin n → ℤ
  antisymm : ∀ v w : Fin n, Q.Adj v w → charge v w + charge w v = 0
  local_bound : ∀ v : Fin n,
    (orderCoeff : ℤ) * contactKeep (contactSupport Q v) 1 -
        (excessCoeff : ℤ) * contactWeight Q v ≤ contactNeighbours Q charge v

namespace PathRankChargeContact

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {co ec : ℕ}

/-- Convert a pair-charge contact datum into a vertex-indexed price datum. -/
noncomputable def toPriceData (c : PathRankChargeContact n Q co ec) :
    PathRankPriceData n Q co ec where
  net := fun v => contactNeighbours Q c.charge v
  net_sum_zero := total_contactNeighbours_eq_zero c.charge c.antisymm
  local_bound := c.local_bound

/-- The pair-charge path-rank inequality. -/
theorem rankBound (c : PathRankChargeContact n Q co ec) :
    (co : ℤ) * (order Q : ℤ) ≤ (ec : ℤ) * exc Q :=
  c.toPriceData.rankBound

end PathRankChargeContact

/-- Graph-level path-rank contact datum for one ambient graph `G`.

The witness-contact degree fields are discharged from `witnessDegree` and the
graph cap in `PathRankContact.ofRank`/`ofContact`.  The path-rank inequality is
now a theorem derived from the graph-indexed contact-price family
`priceContact`, whose total contact sum cancels and whose local bounds sum to
the rank inequality. -/
structure PathRankContact (n : ℕ) (G : SimpleGraph (Fin n)) : Prop where
  /-- Small witnesses have the witness minimum degree eight at supported
  vertices. -/
  witness_min_degree : ∀ Q : SimpleGraph (Fin n), Witness G Q →
    26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
      ∀ v : Fin n, (∃ u : Fin n, Q.Adj v u) → 8 ≤ graphDegree Q v
  /-- Small witnesses satisfy the ambient degree cap inherited from `G`. -/
  witness_degree_cap : ∀ Q : SimpleGraph (Fin n), Witness G Q →
    26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
      ∀ v : Fin n, graphDegree Q v ≤ degreeCap n
  /-- Vertex-indexed path-rank contact prices on every small witness. -/
  priceContact : Nonempty (∀ Q : SimpleGraph (Fin n), Witness G Q →
    26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
      PathRankPriceData n Q 64 102)

namespace PathRankContact

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The residual path-rank inequality, now derived from the contact prices. -/
theorem rank (contact : PathRankContact n G) (Q : SimpleGraph (Fin n))
    (w : Witness G Q) (lo : 26 ≤ order Q) (hi : order Q ≤ 31)
    (he : exc Q ≤ 18) :
    64 * (order Q : ℤ) ≤ 102 * exc Q :=
  (Classical.choice contact.priceContact Q w lo hi he).rankBound

/-- The comparison rank bound carried by a graph-level path-rank contact
datum. -/
theorem toRankBound (contact : PathRankContact n G) :
    RankBound G 26 31 18 64 102 :=
  fun Q w lo hi he => contact.rank Q w lo hi he

/-- Construct graph-level path-rank contact data from an ambient graph and its
vertex-indexed path-rank contact prices.  The witness degree-contact fields are
proved from the ambient witness and graph cap. -/
theorem ofContact (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap n))
    (contact : ∀ Q : SimpleGraph (Fin n), Witness G Q →
      26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
        PathRankChargeContact n Q 64 102) :
    PathRankContact n G where
  witness_min_degree := by
    intro Q w _ _ _ v hv
    obtain ⟨y, hy⟩ := hv
    exact witnessDegree h4 w hy
  witness_degree_cap := by
    intro Q w _ _ _ v
    refine Nat.le_trans ?_ (graphDegree_le_of_cap h4 cap v)
    unfold graphDegree
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (w.1 hu).1
  priceContact := ⟨fun Q w lo hi he => (contact Q w lo hi he).toPriceData⟩

/-- Construct graph-level path-rank contact data from a capped `K₄`-free
ambient graph and its path comparison estimate.  The contact prices are
obtained from the comparison estimate by the vertex-indexed slack
construction, so the old constructor remains compatible. -/
theorem ofRank (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap n))
    (rank : ∀ Q : SimpleGraph (Fin n), Witness G Q →
      26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
        64 * (order Q : ℤ) ≤ 102 * exc Q) :
    PathRankContact n G where
  witness_min_degree := by
    intro Q w _ _ _ v hv
    obtain ⟨y, hy⟩ := hv
    exact witnessDegree h4 w hy
  witness_degree_cap := by
    intro Q w _ _ _ v
    refine Nat.le_trans ?_ (graphDegree_le_of_cap h4 cap v)
    unfold graphDegree
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (w.1 hu).1
  priceContact := ⟨fun Q w lo hi he =>
    PathRankPriceData.ofRank (co := 64) (ec := 102) (rank Q w lo hi he)⟩

end PathRankContact

/-- Parametric path-rank certificate interface.  It is derived from a family
of graph-level `PathRankContact` data over capped `K₄`-free ambient graphs;
the order-67 `PathRank` proof constructs its `N = 67` instance from
`Master.Local`. -/
structure PathRankCatalogue (n : ℕ) where
  /-- Graph-level path-rank contact datum for every capped `K₄`-free host. -/
  contact : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → PathRankContact n G

namespace PathRankCatalogue

/-- Comparison rank bound on capped `K₄`-free graphs, projected from the
graph-level path-rank contact data. -/
theorem rank {n : ℕ} {G : SimpleGraph (Fin n)} (cat : PathRankCatalogue n)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n)) :
    RankBound G 26 31 18 64 102 :=
  (cat.contact (G := G) h4 cap).toRankBound

/-- Construct a path-rank catalogue from a graph-level contact family. -/
def ofGraphContacts {n : ℕ}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) → PathRankContact n G) :
    PathRankCatalogue n where
  contact := data

/-- Construct a path-rank catalogue from ambient-graph path-rank contact
prices via `PathRankContact.ofContact`. -/
noncomputable def ofContact {n : ℕ}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) →
      ∀ Q : SimpleGraph (Fin n), Witness G Q →
        26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
          PathRankChargeContact n Q 64 102) :
    PathRankCatalogue n :=
  ofGraphContacts fun {G} h4 cap =>
    PathRankContact.ofContact (G := G) h4 cap (data (G := G) h4 cap)

/-- Construct a path-rank catalogue from ambient-graph rank estimates via the
graph-contact constructor `PathRankContact.ofRank`. -/
noncomputable def ofRank {n : ℕ}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) → RankBound G 26 31 18 64 102) :
    PathRankCatalogue n :=
  ofGraphContacts fun {G} h4 cap =>
    PathRankContact.ofRank (G := G) h4 cap (data (G := G) h4 cap)

end PathRankCatalogue

/- ## Parametric room/order-floor contact data

The order-67 room argument (`Master.room26`, `Exterior41.order27`) rejects a
witness of order at most `26` using a score/slack contradiction
(`Exterior41.score_contradiction`): a reciprocal offer system gives vertex
scores whose total is bounded below by the triangle rank and bounded above by
`0` from a nonpositive row catalogue.  The generic part of this argument is
ported below for arbitrary `n`; the row catalogue and its coverage of a small
witness are exposed as graph-level contact data.  At order 67 the existing
`Master.Local` room argument supplies the floor (`roomContact_at_67`), and the
generic contradiction verifies the resulting contact datum is sufficient. -/

/-- Numerical score coefficients from `Exterior41.Scores`. -/
def roomScoreA : ℤ := 7426554
/-- Numerical score coefficients from `Exterior41.Scores`. -/
def roomScoreC : ℤ := 27834010

/-- A reciprocal offer system on the edges of a graph, mirroring
`Exterior41.Offers`. -/
structure RoomOffers (n : ℕ) where
  skew : Fin n → Fin n → ℤ
  pay : Fin n → Fin n → ℕ → ℤ
  supply : Fin n → Fin n → ℕ
  demand : Fin n → Fin n → ℕ

/-- Reciprocity and monotonicity conditions for a room offer system. -/
def RoomReciprocal {n : ℕ} (Q : SimpleGraph (Fin n)) (p : RoomOffers n) : Prop :=
  ∀ x y, Q.Adj x y → p.demand x y ≤ p.supply y x ∧
    p.skew x y + p.skew y x = 0 ∧
    ∀ i j, i ≤ j → p.pay x y i ≤ p.pay x y j

/-- Directed edge price of a room offer system. -/
noncomputable def roomPrice {n : ℕ} (p : RoomOffers n) (x y : Fin n) : ℤ :=
  p.skew x y + p.pay x y (p.supply x y) - p.pay y x (p.demand x y)

/-- Vertex adjustment: sum of incident edge prices. -/
noncomputable def roomAdjustment {n : ℕ} (Q : SimpleGraph (Fin n))
    (p : RoomOffers n) (x : Fin n) : ℤ :=
  contactTotal (fun y => contactKeep (Q.Adj x y) (roomPrice p x y))

/-- Ordered link-pair count at a vertex, the parametric analogue of
`Exterior41.linkPairs`. -/
noncomputable def roomLinkPairs {n : ℕ} (Q : SimpleGraph (Fin n)) (x : Fin n) : ℤ :=
  twice (contactRestrict Q (fun y => Q.Adj x y))

/-- Total ordered link-pair count, the parametric analogue of `sixT`. -/
noncomputable def roomSixT {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  contactTotal (fun x => roomLinkPairs Q x)

/-- Vertex score in the room contradiction. -/
noncomputable def roomScore {n : ℕ} (Q : SimpleGraph (Fin n))
    (p : RoomOffers n) (x : Fin n) : ℤ :=
  contactKeep (contactSupport Q x) roomScoreA +
    roomScoreC * (roomLinkPairs Q x - 3 * (graphDegree Q x : ℤ)) +
    roomAdjustment Q p x

theorem roomReversePrice {n : ℕ} {Q : SimpleGraph (Fin n)} {p : RoomOffers n}
    (ok : RoomReciprocal Q p) {x y : Fin n} (e : Q.Adj x y) :
    0 ≤ roomPrice p x y + roomPrice p y x := by
  obtain ⟨a, b, c⟩ := ok x y e
  obtain ⟨d, _, f⟩ := ok y x (Q.adj_symm e)
  have h1 := c _ _ d
  have h2 := f _ _ a
  unfold roomPrice
  omega

theorem roomAdjustment_nonneg {n : ℕ} {Q : SimpleGraph (Fin n)} {p : RoomOffers n}
    (ok : RoomReciprocal Q p) :
    0 ≤ contactTotal (fun x => roomAdjustment Q p x) := by
  let f : Fin n → Fin n → ℤ :=
    fun x y => contactKeep (Q.Adj x y) (roomPrice p x y)
  have h : contactTotal (fun _ : Fin n => 0) ≤
      contactTotal (fun x => contactTotal (f x) + contactTotal (fun y => f y x)) := by
    apply contactTotal_le
    intro x
    rw [← contactTotal_add]
    apply Int.le_trans (Int.le_of_eq contactTotal_zero.symm)
    apply contactTotal_le
    intro y
    by_cases e : Q.Adj x y
    · simp only [f, contactKeep, e, Q.adj_symm e, if_true]
      exact roomReversePrice ok e
    · have ne : ¬ Q.Adj y x := fun h => e (Q.adj_symm h)
      simp [f, contactKeep, e, ne]
  rw [contactTotal_zero, contactTotal_add] at h
  have hB := (contactTotal_transpose f).symm
  rw [hB] at h
  change 0 ≤ contactTotal (fun x => contactTotal (f x))
  linarith

theorem roomAggregate {n : ℕ} {Q : SimpleGraph (Fin n)} {p : RoomOffers n}
    (ok : RoomReciprocal Q p) :
    roomScoreA * (order Q : ℤ) +
        roomScoreC * (roomSixT Q - 3 * twice Q) ≤
      contactTotal (fun x => roomScore Q p x) := by
  have h1 : contactTotal (fun x : Fin n =>
      contactKeep (contactSupport Q x) roomScoreA) =
      roomScoreA * (order Q : ℤ) := by
    rw [contactTotal_keep]
    change (order Q : ℤ) * roomScoreA = roomScoreA * (order Q : ℤ)
    ring
  have hdeg : contactTotal (fun x : Fin n => (graphDegree Q x : ℤ)) = twice Q := rfl
  have hlink : contactTotal (fun x : Fin n => roomLinkPairs Q x) = roomSixT Q := rfl
  have h2 : contactTotal (fun x : Fin n =>
      roomScoreC * (roomLinkPairs Q x - 3 * (graphDegree Q x : ℤ))) =
      roomScoreC * (roomSixT Q - 3 * twice Q) := by
    rw [contactTotal_mul, contactTotal_sub, contactTotal_mul, hlink, hdeg]
  have heq : contactTotal (fun x => roomScore Q p x) =
      roomScoreA * (order Q : ℤ) +
        roomScoreC * (roomSixT Q - 3 * twice Q) +
        contactTotal (fun x => roomAdjustment Q p x) := by
    calc
      contactTotal (fun x => roomScore Q p x) =
          contactTotal (fun x => contactKeep (contactSupport Q x) roomScoreA +
            (roomScoreC * (roomLinkPairs Q x - 3 * (graphDegree Q x : ℤ)) +
              roomAdjustment Q p x)) := by
            apply contactTotal_congr
            intro x
            unfold roomScore
            ring
      _ = contactTotal (fun x : Fin n =>
              contactKeep (contactSupport Q x) roomScoreA) +
            contactTotal (fun x : Fin n =>
              roomScoreC * (roomLinkPairs Q x - 3 * (graphDegree Q x : ℤ))) +
            contactTotal (fun x => roomAdjustment Q p x) := by
            rw [contactTotal_add, contactTotal_add]
            ring
      _ = roomScoreA * (order Q : ℤ) +
            roomScoreC * (roomSixT Q - 3 * twice Q) +
            contactTotal (fun x => roomAdjustment Q p x) := by
            rw [h1, h2]
  rw [heq]
  linarith [roomAdjustment_nonneg ok]

/-- Row-catalogue score certificate for one witness.  `rows` is the finite row
predicate (in the order-67 proof the R13/marked catalogue); `nonpositive`
checks its rows have nonpositive score, and `covers` says the reciprocal
offers cover every supported vertex with a catalogue row. -/
structure RoomScoreContact (n : ℕ) (Q : SimpleGraph (Fin n)) where
  rows : ℕ → ℤ → ℤ → Prop
  nonpositive : ∀ (d : ℕ) (l payment : ℤ), rows d l payment →
    roomScoreA + roomScoreC * (l - 3 * (d : ℤ)) + payment ≤ 0
  offers : RoomOffers n
  reciprocal : RoomReciprocal Q offers
  covers : ∀ x : Fin n, contactSupport Q x →
    rows (graphDegree Q x) (roomLinkPairs Q x) (roomAdjustment Q offers x)
  positive : 0 < order Q

theorem roomScore_zero_isolate {n : ℕ} {Q : SimpleGraph (Fin n)}
    (p : RoomOffers n) {x : Fin n} (h : ¬ contactSupport Q x) :
    roomScore Q p x = 0 := by
  have no : ∀ y : Fin n, ¬ Q.Adj x y := fun y e => h ⟨y, e⟩
  have link : roomLinkPairs Q x = 0 := by
    unfold roomLinkPairs twice
    have zero : ∀ y : Fin n,
        graphDegree (contactRestrict Q (fun z => Q.Adj x z)) y = 0 := by
      intro y
      unfold graphDegree
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro u _ hu
      exact no y hu.2.1
    simp [zero]
  have adj : roomAdjustment Q p x = 0 := by
    unfold roomAdjustment
    have hzero : (fun y : Fin n => contactKeep (Q.Adj x y) (roomPrice p x y)) =
        fun _ : Fin n => (0 : ℤ) := by
      funext y
      simp [contactKeep, no y]
    rw [hzero, contactTotal_zero]
  have deg0 : graphDegree Q x = 0 := by
    unfold graphDegree
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro y _ hy
    exact no y hy
  unfold roomScore
  simp [contactKeep, h, link, adj, deg0]

/-- The generic room score contradiction: a positive-order witness with
triangle rank and a reciprocal nonpositive covering catalogue cannot exist.
This is the parametric form of `Exterior41.score_contradiction`. -/
theorem roomScore_contradiction {n : ℕ} {Q : SimpleGraph (Fin n)}
    (rank : 3 * twice Q ≤ roomSixT Q) (contact : RoomScoreContact n Q) : False := by
  have htotal : contactTotal (fun x => roomScore Q contact.offers x) ≤ 0 := by
    rw [← contactTotal_zero]
    apply contactTotal_le
    intro x
    by_cases hx : contactSupport Q x
    · have row := contact.nonpositive (graphDegree Q x) (roomLinkPairs Q x)
        (roomAdjustment Q contact.offers x) (contact.covers x hx)
      have eq : roomScore Q contact.offers x =
          roomScoreA + roomScoreC * (roomLinkPairs Q x -
            3 * (graphDegree Q x : ℤ)) + roomAdjustment Q contact.offers x := by
        unfold roomScore
        simp [contactKeep, hx]
      rw [eq]
      exact row
    · rw [roomScore_zero_isolate contact.offers hx]
  have agg := roomAggregate contact.reciprocal
  have hpos : 0 < roomScoreA * (order Q : ℤ) := by
    exact mul_pos (by norm_num [roomScoreA])
      (by exact_mod_cast contact.positive)
  have hnonneg : 0 ≤ roomScoreC * (roomSixT Q - 3 * twice Q) := by
    apply mul_nonneg (by norm_num [roomScoreC])
    omega
  linarith

/-- Graph-level room-floor contact datum for one ambient graph `G`: every
small witness carries a room score certificate and the triangle-rank bound. -/
structure RoomFloorContact (n : ℕ) (G : SimpleGraph (Fin n)) where
  /-- Room score certificate on every witness of order at most `26`. -/
  score : ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q ≤ 26 →
    RoomScoreContact n Q
  /-- Triangle-rank bound on every small witness (the parametric
  `Exterior41.Rank` / `triangle_rank` input). -/
  rank : ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q ≤ 26 →
    3 * twice Q ≤ roomSixT Q
  /-- Every witness has positive order. -/
  positive : ∀ Q : SimpleGraph (Fin n), Witness G Q → 0 < order Q

namespace RoomFloorContact

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Parametric room floor: the contact data excludes witnesses of order at
most `26`. -/
theorem floor (data : RoomFloorContact n G) : OrderFloor G 27 := by
  intro Q w
  by_contra hnot
  have small : order Q ≤ 26 := by omega
  have cert := data.score Q w small
  have pos : 0 < order Q := data.positive Q w
  -- transport positivity into the certificate's row contradiction
  have cert' : RoomScoreContact n Q := { cert with positive := pos }
  exact roomScore_contradiction (data.rank Q w small) cert'

/-- A raw witness order floor yields the contact datum vacuously on the
excluded small-witness range.  This keeps the exact order-67 construction from
`Master.Local` available through `RoomContact.ofFloor`. -/
noncomputable def ofFloor (floor : OrderFloor G 27) : RoomFloorContact n G where
  score := fun Q w small =>
    False.elim (by have h := floor Q w; omega)
  rank := fun Q w small =>
    False.elim (by have h := floor Q w; omega)
  positive := fun Q w => by
    have h := floor Q w
    omega

end RoomFloorContact

/-- Graph-level room/order-floor contact datum for one ambient graph `G`. -/
structure RoomContact (n : ℕ) (G : SimpleGraph (Fin n)) : Prop where
  /-- Witness minimum degree eight at supported vertices. -/
  witness_min_degree : ∀ Q : SimpleGraph (Fin n), Witness G Q →
    ∀ v : Fin n, (∃ u : Fin n, Q.Adj v u) → 8 ≤ graphDegree Q v
  /-- Graph-level room score contact data implying the order floor. -/
  contact : Nonempty (RoomFloorContact n G)

namespace RoomContact

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The fixed-host witness order floor derived from the room contact data. -/
theorem floor (contact : RoomContact n G) (Q : SimpleGraph (Fin n))
    (w : Witness G Q) : 27 ≤ order Q :=
  RoomFloorContact.floor (Classical.choice contact.contact) Q w

/-- The order floor carried by a graph-level room contact datum. -/
theorem toOrderFloor (contact : RoomContact n G) : OrderFloor G 27 :=
  fun Q w => contact.floor Q w

/-- Construct graph-level room contact data from an ambient `K₄`-free graph
and its room score contact data.  The witness degree-contact field is derived
from `witnessDegree`. -/
theorem ofContact (h4 : G.CliqueFree 4)
    (data : RoomFloorContact n G) : RoomContact n G where
  witness_min_degree := by
    intro Q w v hv
    obtain ⟨y, hy⟩ := hv
    exact witnessDegree h4 w hy
  contact := ⟨data⟩

/-- Construct graph-level room contact data from a capped `K₄`-free ambient
graph and its witness order floor.  The witness degree-contact field is
derived from `witnessDegree`. -/
theorem ofFloor (h4 : G.CliqueFree 4) (floor : OrderFloor G 27) :
    RoomContact n G where
  witness_min_degree := by
    intro Q w v hv
    obtain ⟨y, hy⟩ := hv
    exact witnessDegree h4 w hy
  contact := ⟨RoomFloorContact.ofFloor floor⟩

end RoomContact

/-- Parametric room certificate interface.  It is derived from a family of
graph-level `RoomContact` data over capped `K₄`-free ambient graphs in the
high-count window; the order-67 `Room` argument constructs its `N = 67`
instance from `Master.Local`. -/
structure RoomCatalogue (n : ℕ) where
  /-- Graph-level room/order-floor contact datum for every capped host in the
  high-count window. -/
  contact : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) →
    highCountThreshold n - 7 ≤ graphHighCount G → RoomContact n G

namespace RoomCatalogue

/-- Fixed-host order floor from the high-count window, projected from the
graph-level room contact datum. -/
theorem floor {n : ℕ} {G : SimpleGraph (Fin n)} (cat : RoomCatalogue n)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n))
    (hhi : highCountThreshold n - 7 ≤ graphHighCount G) :
    OrderFloor G 27 :=
  (cat.contact (G := G) h4 cap hhi).toOrderFloor

/-- Construct a room catalogue from a graph-level contact family. -/
def ofGraphContacts {n : ℕ}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) →
      highCountThreshold n - 7 ≤ graphHighCount G → RoomContact n G) :
    RoomCatalogue n where
  contact := data

/-- Construct a room catalogue from ambient-graph order floors via the
graph-contact constructor `RoomContact.ofFloor`. -/
noncomputable def ofFloor {n : ℕ}
    (data : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) →
      highCountThreshold n - 7 ≤ graphHighCount G → OrderFloor G 27) :
    RoomCatalogue n :=
  ofGraphContacts fun {G} h4 cap hhi =>
    RoomContact.ofFloor (G := G) h4 (data (G := G) h4 cap hhi)

end RoomCatalogue

/-- Parametric local price tests: every witness in a capped `K₄`-free host
satisfies the weak numerical price inequality and the small-order parity
non-equality.  The order-67 local price census proves this instance; the
general layer keeps it as a conditional input. -/
def LocalPriceTests (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → LocalTests G

/-- Structured local hypothesis indexed by the ambient order `n`.

The two former certificate inputs are now graph-level contact families:
`pathContact` and `roomContact`.  The associated `PathRankCatalogue n` and
`RoomCatalogue n` are derived certificates (`Local.pathCertificate` and
`Local.roomCertificate`), not independent assumptions.

All five former explicit density fields are discharged by parametric theorems:
`rank` and `fixedFloor` from the derived certificates through `pathRank` and
`roomFloor`, and `largeFloor`, `omittedGain`, and `transfer` from
`LocalPriceTests` (using the ported energy/live-deletion gain argument). -/
structure Local (n : ℕ) where
  /-- Graph-level path-rank contact family over capped `K₄`-free hosts. -/
  pathContact : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → PathRankContact n G
  /-- Graph-level room/order-floor contact family over capped hosts in the
  high-count window. -/
  roomContact : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) →
    highCountThreshold n - 7 ≤ graphHighCount G → RoomContact n G
  /-- Local price tests on every capped `K₄`-free host. -/
  prices : LocalPriceTests n
  /-- The order-67 local-catalogue interface, vacuous away from `n = 67`. -/
  order67Local : n = 67 → Erdos151.Order67.Master.Local

namespace Local

/-- The path-rank catalogue derived from the graph-level path-rank contact
family of a structured local hypothesis. -/
noncomputable def pathCertificate {n : ℕ} (a : Local n) :
    PathRankCatalogue n :=
  PathRankCatalogue.ofGraphContacts a.pathContact

/-- The room catalogue derived from the graph-level room contact family of a
structured local hypothesis. -/
noncomputable def roomCertificate {n : ℕ} (a : Local n) :
    RoomCatalogue n :=
  RoomCatalogue.ofGraphContacts a.roomContact

/-- Assemble a structured local hypothesis directly from graph-level contact
families, local price tests, and the order-67 interface. -/
noncomputable def ofGraphContacts {n : ℕ}
    (pathContact : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) → PathRankContact n G)
    (roomContact : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
      graphCap G (degreeCap n) →
      highCountThreshold n - 7 ≤ graphHighCount G → RoomContact n G)
    (prices : LocalPriceTests n)
    (order67Local : n = 67 → Erdos151.Order67.Master.Local) :
    Local n where
  pathContact := pathContact
  roomContact := roomContact
  prices := prices
  order67Local := order67Local

end Local

/-- Strict density on every witness of `G`, the parametric analogue of
`LowerDensity.Strict`. -/
def Strict {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → (order Q : ℤ) < 2 * exc Q

/-- Weak numerical price bound on every witness of `G`. -/
def WeakPrice {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q →
    760 * (order Q : ℤ) ≤ 1524 * exc Q

/-- Small-order non-equality bound on every witness of `G`. -/
def NoEquality {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q ≤ 37 →
    (order Q : ℤ) ≠ 2 * exc Q

/-- Parametric omitted-active-vertex gain, mirroring
`LowerDensity.omittedGain` and the gain used by `Master.proper_gain`: if a
witness omits part of the active support, its excess increases by at least
`8` on the active-support graph `J G`. -/
def ProperGain {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q < supportSize G →
    exc Q + 8 ≤ exc (J G)

/-- Parametric weak-price inequality (the `LowerDensity.weakPrice`
obligation): local price tests at a witness yield
`760 * order Q ≤ 1524 * exc Q`. -/
theorem weakPrice {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (_w : Witness G Q) (tests : PriceTests Q) :
    760 * (order Q : ℤ) ≤ 1524 * exc Q :=
  tests.weak

/-- Parametric strictness transfer (the `LowerDensity.individual` obligation):
at a witness of order at most `37`, the weak price inequality and the
small-order non-equality force `order Q < 2 * exc Q`. -/
theorem individual {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) (tests : PriceTests Q) (small : order Q ≤ 37) :
    (order Q : ℤ) < 2 * exc Q := by
  have hw := weakPrice w tests
  have hne := tests.ne_of_small small
  omega

/-- Parametric strict-density transfer (the `LowerDensity.strict` obligation):
under support size at most `37`, local price tests on all witnesses yield
strict density on every witness. -/
theorem strict {n : ℕ} {G : SimpleGraph (Fin n)}
    (small : supportSize G ≤ 37) (tests : LocalTests G) :
    Strict G := by
  intro Q w
  exact individual w (tests Q w)
    (Nat.le_trans (Witness.order_le_supportSize w) small)

/-- A local price-test hypothesis supplies the global weak-price predicate. -/
theorem localTests_weakPrice {n : ℕ} {G : SimpleGraph (Fin n)}
    (tests : LocalTests G) : WeakPrice G :=
  fun Q w => weakPrice w (tests Q w)

/-- A local price-test hypothesis supplies the global small-order
non-equality predicate. -/
theorem localTests_noEquality {n : ℕ} {G : SimpleGraph (Fin n)}
    (tests : LocalTests G) : NoEquality G :=
  fun Q w small => (tests Q w).ne_of_small small

/-- Parametric proper-gain transfer (the `Master.proper_gain` obligation):
an individual witness of order strictly below the active support gains the
eight-unit excess increase on `J G`. -/
theorem proper_gain {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) (proper : order Q < supportSize G)
    (gain : ProperGain G) :
    exc Q + 8 ≤ exc (J G) :=
  gain Q w proper

/-- The `omittedGain` field of a structured `GeneralLower.Local` hypothesis
supplies the parametric `ProperGain` predicate. -/
theorem properGain_of_local {n : ℕ} {G : SimpleGraph (Fin n)}
    {P : FactsParams n} (a : GeneralLower.Local P)
    (free : G.CliqueFree 4) (cap : graphCap G (degreeCap n))
    (fl : OrderFloor G P.orderFloor) : ProperGain G :=
  fun Q w proper => a.omittedGain free cap fl Q w proper

/-- Local price tests plus support size at most `37` feed the
already-parametric `individual14` excess floor. -/
theorem individual14_of_localTests {n : ℕ} {G : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27) (small : supportSize G ≤ 37)
    (tests : LocalTests G) :
    ∀ Q : SimpleGraph (Fin n), Witness G Q → 14 ≤ exc Q :=
  individual14 fl (strict small tests)

/-- Local price tests plus support size at most `37` supply `LargeTests`, so
the already-parametric `individual18` excess floor applies. -/
theorem individual18_of_localTests {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102)
    (small : supportSize G ≤ 37) (tests : LocalTests G)
    (w : Witness G Q) :
    18 ≤ exc Q :=
  individual18 fl rank
    (fun R wR _ _ => strict small tests R wR) w

/-- Exact order-67 specialization of the parametric weak-price transfer. -/
theorem weakPrice_at_67 {G Q : SimpleGraph (Fin 67)}
    (w : Witness G Q) (tests : PriceTests Q) :
    760 * (order Q : ℤ) ≤ 1524 * exc Q :=
  weakPrice w tests

/-- Exact order-67 specialization of the parametric strictness transfer. -/
theorem individual_at_67 {G Q : SimpleGraph (Fin 67)}
    (w : Witness G Q) (tests : PriceTests Q) (small : order Q ≤ 37) :
    (order Q : ℤ) < 2 * exc Q :=
  individual w tests small

/-- Exact order-67 specialization of the parametric strict-density transfer. -/
theorem strict_at_67 {G : SimpleGraph (Fin 67)}
    (small : supportSize G ≤ 37) (tests : LocalTests G) :
    Strict G :=
  strict small tests

/-- Exact order-67 specialization of the parametric proper-gain transfer. -/
theorem proper_gain_at_67 {G Q : SimpleGraph (Fin 67)}
    (w : Witness G Q) (proper : order Q < supportSize G)
    (gain : ProperGain G) :
    exc Q + 8 ≤ exc (J G) :=
  proper_gain w proper gain

/- ## Parametric graph infrastructure for the remaining local obligations

These definitions mirror the order-67 `Host`, restriction, support, total,
mass, and crossing layers on an arbitrary `Fin n` graph.  The genuinely
combinatorial cut and price-census inputs remain explicit hypotheses. -/

/-- Spanning subgraph relation between two `Fin n` simple graphs. -/
def Sub {n : ℕ} (Q H : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃x y : Fin n⦄, Q.Adj x y → H.Adj x y

theorem Sub.refl {n : ℕ} (Q : SimpleGraph (Fin n)) : Sub Q Q :=
  fun _ _ h => h

theorem Sub.trans {n : ℕ} {Q H J : SimpleGraph (Fin n)}
    (s : Sub Q H) (t : Sub H J) : Sub Q J :=
  fun _ _ h => t (s h)

/-- Degree monotonicity for spanning subgraphs. -/
theorem graphDegree_mono {n : ℕ} {Q H : SimpleGraph (Fin n)}
    (s : Sub Q H) (v : Fin n) : graphDegree Q v ≤ graphDegree H v := by
  unfold graphDegree
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact s hu

/-- Support of a graph, the parametric analogue of `WitnessCore.support`. -/
def support {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ y : Fin n, Q.Adj v y

/-- `order Q` is the `gcount` of the support of `Q`. -/
theorem order_support_eq {n : ℕ} (Q : SimpleGraph (Fin n)) :
    order Q = gcount (support Q) :=
  rfl

/-- `supportSize G` is the `gcount` of the active support. -/
theorem supportSize_eq_gcount_active {n : ℕ} (G : SimpleGraph (Fin n)) :
    supportSize G = gcount (active G) :=
  rfl

/-- A vertex lies in the support iff its degree is positive. -/
theorem support_iff_degree_pos {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) :
    support Q v ↔ 0 < graphDegree Q v := by
  unfold support graphDegree
  constructor
  · rintro ⟨y, hy⟩
    apply Finset.card_pos.mpr
    refine ⟨y, ?_⟩
    simp [hy]
  · intro h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨y, hy⟩

theorem support_ne_zero_of_not {n : ℕ} {Q : SimpleGraph (Fin n)} {v : Fin n}
    (h : ¬ support Q v) : graphDegree Q v = 0 := by
  have := (support_iff_degree_pos Q v).not.mp h
  omega

theorem support_sub_active {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) {v : Fin n} (hv : support Q v) : active G v := by
  obtain ⟨y, hy⟩ := hv
  exact (support_J_iff_active (G := G) v).mp
    ⟨y, witness_sub_J w hy⟩

/-- `Supported Q S` means every witness-support vertex belongs to `S`. -/
def Supported {n : ℕ} (Q : SimpleGraph (Fin n)) (S : Fin n → Prop) : Prop :=
  ∀ x : Fin n, support Q x → S x

/-- Restricting a simple graph to a vertex predicate. -/
def restrictGraph {n : ℕ} (Q : SimpleGraph (Fin n)) (S : Fin n → Prop) :
    SimpleGraph (Fin n) where
  Adj x y := Q.Adj x y ∧ S x ∧ S y
  symm.symm := by
    rintro x y ⟨h, hx, hy⟩
    exact ⟨Q.adj_symm h, hy, hx⟩
  loopless.irrefl := fun x h => Q.irrefl h.1

/-- Mark first, then restrict, mirroring `WitnessCore.inherited`. -/
def inherited {n : ℕ} (G : SimpleGraph (Fin n)) (S : Fin n → Prop) :
    SimpleGraph (Fin n) :=
  restrictGraph (Erdos151.General.markedGraph G) S

/-- A spanning subgraph of `inherited G S` is a spanning subgraph of the
marked graph whose support is contained in `S`. -/
theorem sub_inherited_iff {n : ℕ} {G Q : SimpleGraph (Fin n)}
    {S : Fin n → Prop} :
    Sub Q (inherited G S) ↔
      Sub Q (Erdos151.General.markedGraph G) ∧ Supported Q S := by
  constructor
  · intro h
    refine ⟨fun x y e => (h e).1, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hx
    exact (h hy).2.1
  · rintro ⟨h, s⟩ x y e
    exact ⟨h e, s x ⟨y, e⟩, s y ⟨x, Q.adj_symm e⟩⟩

/-- Colouring monotonicity for spanning subgraphs. -/
theorem graphColourable_mono {n : ℕ} {Q H : SimpleGraph (Fin n)}
    (good : GraphColourable H) (sub : Sub Q H) : GraphColourable Q := by
  obtain ⟨c, hc⟩ := good
  exact ⟨c, hc.1, fun x y z xy yz zx => hc.2 x y z (sub xy) (sub yz) (sub zx)⟩

/-- Nodes surviving in witnesses supported on `S`. -/
def live {n : ℕ} (G : SimpleGraph (Fin n)) (S : Fin n → Prop) (x : Fin n) : Prop :=
  ∃ Q : SimpleGraph (Fin n), Witness G Q ∧ Supported Q S ∧ support Q x

theorem live_subset {n : ℕ} {G : SimpleGraph (Fin n)} {S : Fin n → Prop}
    {x : Fin n} (h : live G S x) : S x := by
  obtain ⟨_, _, s, hx⟩ := h
  exact s x hx

theorem live_mono {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Fin n → Prop}
    (sub : ∀ x, S x → T x) {x : Fin n} (h : live G S x) : live G T x := by
  obtain ⟨Q, w, s, hx⟩ := h
  exact ⟨Q, w, fun y hy => sub y (s y hy), hx⟩

theorem supported_live {n : ℕ} {G Q : SimpleGraph (Fin n)} {S : Fin n → Prop}
    (w : Witness G Q) (s : Supported Q S) : Supported Q (live G S) :=
  fun _ hx => ⟨Q, w, s, hx⟩

theorem sub_own_support {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) : Sub Q (inherited G (support Q)) :=
  sub_inherited_iff.mpr ⟨w.1, fun _ h => h⟩

/-- The live restricted host `liveJ G Y`. -/
def liveJ {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Fin n → Prop) :
    SimpleGraph (Fin n) :=
  inherited G (live G Y)

/-- Every witness supported in `Y` is a spanning subgraph of `liveJ G Y`. -/
theorem liveInside {n : ℕ} {G Q : SimpleGraph (Fin n)} {Y : Fin n → Prop}
    (w : Witness G Q) (s : Supported Q Y) : Sub Q (liveJ G Y) :=
  sub_inherited_iff.mpr ⟨w.1, supported_live w s⟩

/-- Support of `liveJ G Y` is exactly the live set. -/
theorem support_liveJ_iff {n : ℕ} {G : SimpleGraph (Fin n)} {Y : Fin n → Prop}
    (v : Fin n) : support (liveJ G Y) v ↔ live G Y v := by
  constructor
  · rintro ⟨y, hy⟩
    exact hy.2.1
  · intro hv
    obtain ⟨Q, w, s, hQv⟩ := hv
    obtain ⟨y, hy⟩ := hQv
    refine ⟨y, ?_⟩
    exact ⟨w.1 hy, ⟨Q, w, s, ⟨y, hy⟩⟩, ⟨Q, w, s, ⟨v, Q.adj_symm hy⟩⟩⟩

/-- The live restricted host has order equal to the live count. -/
theorem liveOrder {n : ℕ} {G : SimpleGraph (Fin n)} {Y : Fin n → Prop} :
    order (liveJ G Y) = gcount (live G Y) := by
  rw [order_support_eq]
  apply gcount_congr
  intro v
  exact support_liveJ_iff v

/-- Forward witness-existence obligation for restricted graphs. -/
def InheritedWitness {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Fin n → Prop, ¬ GraphColourable (inherited G S) →
    ∃ Q : SimpleGraph (Fin n), Witness G Q ∧ Supported Q S

/-- Witness-existence obligation from non-colourability of the marked graph. -/
def WitnessExistence {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ Erdos151.General.Colourable G → ∃ Q : SimpleGraph (Fin n), Witness G Q

/-- A witness supported on `S` certifies non-colourability of `inherited G S`. -/
theorem noncolourable_inherited_of_witness {n : ℕ} {G Q : SimpleGraph (Fin n)}
    {S : Fin n → Prop} (w : Witness G Q) (s : Supported Q S) :
    ¬ GraphColourable (inherited G S) := by
  intro good
  exact w.2.1 (graphColourable_mono good (sub_inherited_iff.mpr ⟨w.1, s⟩))

/-- Non-colourability of a restricted host is equivalent to the existence of
a witness supported on the restriction.  This is the parametric form of
`WitnessCore.noncolourable_inherited_iff` and discharges the
`InheritedWitness` obligation. -/
theorem noncolourable_inherited_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Fin n → Prop} :
    ¬ GraphColourable (inherited G S) ↔
      ∃ Q : SimpleGraph (Fin n), Witness G Q ∧ Supported Q S := by
  constructor
  · intro bad
    have hbad : ¬ Erdos151.Order67.Reduction.Colourable
        (toOrderGraph (inherited G S)) :=
      fun hc => bad ((graphColourable_iff_orderColourable).mpr hc)
    obtain ⟨J, hsub, hm⟩ :=
      Erdos151.Order67.Reduction.exists_minimal hbad
    let Q : SimpleGraph (Fin n) := ofOrderGraph J
    have hQmin : Minimal Q := by
      apply minimal_iff_orderMinimal.mpr
      rw [toOrderGraph_ofOrderGraph]
      exact hm
    refine ⟨Q, ⟨?_, hQmin⟩, ?_⟩
    · intro x y hxy
      have hH : (inherited G S).Adj x y := hsub hxy
      exact hH.1
    · intro v hv
      obtain ⟨y, hy⟩ := hv
      exact (hsub hy).2.1
  · rintro ⟨Q, w, s⟩
    exact noncolourable_inherited_of_witness w s

/-- The restricted witness-existence obligation holds unconditionally on every
finite graph. -/
theorem inheritedWitness_all {n : ℕ} (G : SimpleGraph (Fin n)) :
    InheritedWitness G :=
  fun _ bad => (noncolourable_inherited_iff).mp bad

/-- Witness existence from non-colourability holds unconditionally on every
finite graph. -/
theorem witnessExistence_all {n : ℕ} (G : SimpleGraph (Fin n)) :
    WitnessExistence G :=
  fun bad => (Erdos151.GeneralLower.noncolourable_iff_witness).mp bad

/-- Exact order-67 specialization of restricted witness existence. -/
theorem noncolourable_inherited_iff_at_67 {G : SimpleGraph (Fin 67)}
    {S : Fin 67 → Prop} :
    ¬ GraphColourable (inherited G S) ↔
      ∃ Q : SimpleGraph (Fin 67), Witness G Q ∧ Supported Q S :=
  noncolourable_inherited_iff

/-- Exact order-67 specialization of universally restricted witness existence. -/
theorem inheritedWitness_all_at_67 (G : SimpleGraph (Fin 67)) :
    InheritedWitness G :=
  inheritedWitness_all G

/-- Exact order-67 specialization of witness existence from non-colourability. -/
theorem witnessExistence_all_at_67 (G : SimpleGraph (Fin 67)) :
    WitnessExistence G :=
  witnessExistence_all G

/-- Terminal characterization for deleting a predicate from a live set. -/
theorem terminal_iff_hit {n : ℕ} {G : SimpleGraph (Fin n)}
    (S D : Fin n → Prop) :
    GraphColourable (inherited G (fun x => S x ∧ ¬ D x)) ↔
      ∀ Q : SimpleGraph (Fin n), Witness G Q → Supported Q S →
        ∃ x : Fin n, support Q x ∧ D x := by
  constructor
  · intro good Q w s
    apply Classical.byContradiction
    intro miss
    exact noncolourable_inherited_of_witness (G := G) (S := fun x => S x ∧ ¬ D x)
      w (fun x hx => ⟨s x hx, fun d => miss ⟨x, hx, d⟩⟩) good
  · intro hit
    apply Classical.byContradiction
    intro bad
    obtain ⟨Q, w, s⟩ := (noncolourable_inherited_iff).mp bad
    obtain ⟨x, hx, d⟩ := hit Q w (fun y hy => (s y hy).1)
    exact (s x hx).2 d

/-- Complement of a vertex predicate. -/
def complement {n : ℕ} (S : Fin n → Prop) : Fin n → Prop :=
  fun x => ¬ S x

/-- Killing a predicate hits every surviving witness. -/
theorem colourable_compl_iff_hit {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : Fin n → Prop) :
    GraphColourable (inherited G (fun x => ¬ D x)) ↔
      ∀ Q : SimpleGraph (Fin n), Witness G Q → ∃ x : Fin n, support Q x ∧ D x := by
  constructor
  · intro good Q w
    apply Classical.byContradiction
    intro miss
    refine noncolourable_inherited_of_witness (G := G) (S := fun x => ¬ D x) w ?_ good
    intro x hx
    exact fun d => miss ⟨x, hx, d⟩
  · intro hit
    apply Classical.byContradiction
    intro bad
    obtain ⟨Q, w, s⟩ := (noncolourable_inherited_iff).mp bad
    obtain ⟨x, hx, d⟩ := hit Q w
    exact (s x hx) d

/- ### Ambient totals, masses, and weight identities -/

noncomputable def total {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  ∑ v : Fin n, f v

noncomputable def keep (P : Prop) (a : ℤ) : ℤ :=
  if P then a else 0

theorem total_congr {n : ℕ} {f g : Fin n → ℤ} (h : ∀ x, f x = g x) :
    total f = total g :=
  Finset.sum_congr rfl fun x _ => h x

theorem total_le {n : ℕ} {f g : Fin n → ℤ} (h : ∀ x, f x ≤ g x) :
    total f ≤ total g :=
  Finset.sum_le_sum fun x _ => h x

theorem total_zero {n : ℕ} : total (fun _ : Fin n => 0) = 0 := by
  simp [total]

theorem total_add {n : ℕ} (f g : Fin n → ℤ) :
    total (fun x => f x + g x) = total f + total g := by
  simp [total, Finset.sum_add_distrib]

theorem total_sub {n : ℕ} (f g : Fin n → ℤ) :
    total (fun x => f x - g x) = total f - total g := by
  simp [total, Finset.sum_sub_distrib]

theorem total_mul {n : ℕ} (k : ℤ) (f : Fin n → ℤ) :
    total (fun x => k * f x) = k * total f := by
  simp [total, Finset.mul_sum]

theorem transpose {n : ℕ} (f : Fin n → Fin n → ℤ) :
    total (fun x => total (f x)) =
      total (fun y => total (fun x => f x y)) := by
  unfold total
  exact Finset.sum_comm

theorem total_keep {n : ℕ} (S : Fin n → Prop) (a : ℤ) :
    total (fun v => keep (S v) a) = (gcount S : ℤ) * a := by
  unfold total keep gcount graphSupport
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, mul_comm]

theorem total_indicator {n : ℕ} (S : Fin n → Prop) :
    total (fun v => keep (S v) 1) = (gcount S : ℤ) := by
  rw [total_keep]
  simp

theorem take_out {n : ℕ} (P : Prop) (f : Fin n → ℤ) :
    keep P (total f) = total (fun x => keep P (f x)) := by
  by_cases h : P <;> simp [keep, h, total_zero]

/-- Vertex weight `degree - 8` on support (zero on isolates). -/
noncomputable def weight {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) : ℤ :=
  (graphDegree Q v : ℤ) - 8 * keep (support Q v) 1

theorem sum_weight {n : ℕ} (Q : SimpleGraph (Fin n)) :
    total (weight Q) = exc Q := by
  have hord : total (fun v => keep (support Q v) 1) = (order Q : ℤ) := by
    rw [total_indicator]
    rfl
  unfold total weight exc twice
  rw [Finset.sum_sub_distrib]
  have hmul : (∑ v : Fin n, 8 * keep (support Q v) 1) =
      8 * (∑ v : Fin n, keep (support Q v) 1) := by
    rw [Finset.mul_sum]
  rw [hmul]
  have hsum : (∑ v : Fin n, keep (support Q v) 1) = (order Q : ℤ) := by
    simpa [total] using hord
  rw [hsum]

/-- Number of neighbours in `T`. -/
noncomputable def into {n : ℕ} (Q : SimpleGraph (Fin n))
    (T : Fin n → Prop) (v : Fin n) : ℕ :=
  gcount (fun y => T y ∧ Q.Adj v y)

/-- Directed vertex-to-set incidence mass. -/
noncomputable def mass {n : ℕ} (Q : SimpleGraph (Fin n))
    (S T : Fin n → Prop) : ℤ :=
  total (fun v => keep (S v) (into Q T v : ℤ))

/-- Minimum-degree-eight property on the support. -/
def MinEight {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, support Q v → 8 ≤ graphDegree Q v

/-- Crossing charge: the mass of `R` crossing from the support of `Q` to its
complement is bounded by the excess difference `exc H - exc Q`. -/
theorem crossingCharge {n : ℕ} {H Q R : SimpleGraph (Fin n)}
    (floor : MinEight H) (q : Sub Q H) (r : Sub R H) :
    mass R (support Q) (complement (support Q)) ≤ exc H - exc Q := by
  rw [← sum_weight H, ← sum_weight Q, ← total_sub]
  unfold mass
  apply total_le
  intro v
  by_cases h : support Q v
  · have s : support H v := by
      obtain ⟨y, hy⟩ := h
      exact ⟨y, q hy⟩
    have capacity : graphDegree Q v + into R (complement (support Q)) v ≤
        graphDegree H v := by
      change gcount (fun y => Q.Adj v y) +
        gcount (fun y => complement (support Q) y ∧ R.Adj v y) ≤
          gcount (fun y => H.Adj v y)
      apply gcount_disjoint_le (S := fun y => Q.Adj v y)
        (T := fun y => complement (support Q) y ∧ R.Adj v y)
        (U := fun y => H.Adj v y)
      · intro y hy
        exact q hy
      · intro y hy
        exact r hy.2
      · intro y hy hT
        exact hT.1 ⟨v, Q.adj_symm hy⟩
    unfold weight keep
    simp only [h, s, if_true]
    have hcap : (graphDegree Q v : ℤ) + (into R (complement (support Q)) v : ℤ) ≤
        (graphDegree H v : ℤ) := by exact_mod_cast capacity
    omega
  · have hQ0 : graphDegree Q v = 0 := support_ne_zero_of_not h
    have hQ0' : (graphDegree Q v : ℤ) = 0 := by exact_mod_cast hQ0
    by_cases hs : support H v
    · have hfloor := floor v hs
      have hsInt : (8 : ℤ) ≤ (graphDegree H v : ℤ) := by exact_mod_cast hfloor
      unfold weight keep
      simp only [h, hs, if_true, if_false]
      rw [hQ0']
      omega
    · have hH0 : graphDegree H v = 0 := support_ne_zero_of_not hs
      have hH0' : (graphDegree H v : ℤ) = 0 := by exact_mod_cast hH0
      unfold weight keep
      simp only [h, hs, if_false]
      rw [hQ0', hH0']
      omega

theorem gcount_eq_filter_length {n : ℕ} (S : Fin n → Prop) :
    gcount S = ((List.finRange n).filter (fun x => decide (S x))).length := by
  classical
  let l := (List.finRange n).filter (fun x => decide (S x))
  have hnodup : l.Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  have hset : Finset.univ.filter S = l.toFinset := by
    ext x
    simp [l]
  unfold gcount graphSupport
  rw [hset, hcard]

namespace CutAux

private theorem total_eq_list_sum {n : ℕ} (f : Fin n → ℤ) :
    total f = ((List.finRange n).map f).sum := by
  have h := List.sum_toFinset f (l := List.finRange n) (List.nodup_finRange n)
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  calc total f = Finset.univ.sum f := rfl
    _ = (List.finRange n).toFinset.sum f := by rw [hto]
    _ = ((List.finRange n).map f).sum := h

private theorem collect_length {n : ℕ} (f : Fin n → List (Fin n × Fin n)) :
    ((List.finRange n).flatMap f).length =
      ∑ x : Fin n, (f x).length := by
  rw [List.length_flatMap]
  have h := List.sum_toFinset (fun x : Fin n => (f x).length)
    (l := List.finRange n) (List.nodup_finRange n)
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  calc ((List.finRange n).map (fun x => (f x).length)).sum
      = (List.finRange n).toFinset.sum (fun x => (f x).length) := h.symm
    _ = Finset.univ.sum (fun x : Fin n => (f x).length) := by rw [hto]
    _ = ∑ x : Fin n, (f x).length := rfl

private theorem inner_len {n : ℕ} (R : SimpleGraph (Fin n))
    (S : Fin n → Prop) (x : Fin n) :
    ((List.finRange n).flatMap fun y =>
      if S x ∧ ¬ S y ∧ R.Adj x y then [(x,y)] else []).length =
    if S x then gcount (fun y : Fin n => ¬ S y ∧ R.Adj x y) else 0 := by
  classical
  rw [List.length_flatMap]
  by_cases hx : S x
  · simp only [hx, true_and, if_true]
    have h1 : (List.map (fun a : Fin n =>
        (if ¬ S a ∧ R.Adj x a then [(x, a)] else []).length)
        (List.finRange n)).sum =
        ((List.finRange n).filter (fun y => decide (¬ S y ∧ R.Adj x y))).length := by
      induction (List.finRange n) with
      | nil => simp
      | cons y ys ih =>
        by_cases hc : ¬ S y ∧ R.Adj x y
        · simp [hc, ih]; omega
        · simp [hc, ih]
    rw [h1, gcount_eq_filter_length]
    apply congrArg List.length
    apply List.filter_congr
    intro y _
    by_cases h : ¬ S y ∧ R.Adj x y <;> simp [h]
  · simp [hx]

private noncomputable def positions {n : ℕ} (R : SimpleGraph (Fin n))
    (S : Fin n → Prop) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun x =>
    (List.finRange n).flatMap fun y =>
      if S x ∧ ¬ S y ∧ R.Adj x y then [(x,y)] else []

private theorem positions_length {n : ℕ} (R : SimpleGraph (Fin n))
    (S : Fin n → Prop) :
    ((positions R S).length : ℤ) = mass R S (complement S) := by
  unfold positions mass into
  have hlen : ((List.finRange n).flatMap fun x =>
      (List.finRange n).flatMap fun y =>
        if S x ∧ ¬ S y ∧ R.Adj x y then [(x, y)] else []).length =
      ∑ x : Fin n, ((List.finRange n).flatMap fun y =>
        if S x ∧ ¬ S y ∧ R.Adj x y then [(x, y)] else []).length :=
    collect_length _
  rw [hlen]
  push_cast
  rw [total_eq_list_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [inner_len]
  by_cases hx : S x
  · simp [complement, keep, hx]
  · simp [complement, keep, hx]

private theorem positions_mem {n : ℕ} {R : SimpleGraph (Fin n)}
    {S : Fin n → Prop} {x y : Fin n} :
    (x,y) ∈ positions R S ↔ S x ∧ ¬ S y ∧ R.Adj x y := by
  classical
  unfold positions
  constructor
  · intro h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,t⟩ := List.mem_flatMap.mp h
    split at t
    · rename_i cond
      simp only [List.mem_singleton, Prod.mk.injEq] at t
      obtain ⟨rfl,rfl⟩ := t
      exact cond
    · contradiction
  · intro h
    refine List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_flatMap.mpr
      ⟨y, List.mem_finRange _, ?_⟩⟩
    rw [if_pos h]
    exact List.mem_cons_self ..

private def conflict {n : ℕ} (R : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n × Fin n) where
  Adj e f := (e.1 = f.1 ∧ R.Adj e.2 f.2) ∨ (e.2 = f.2 ∧ R.Adj e.1 f.1)
  symm.symm := by
    rintro e f (⟨a,h⟩|⟨a,h⟩)
    · exact .inl ⟨a.symm, R.adj_symm h⟩
    · exact .inr ⟨a.symm, R.adj_symm h⟩
  loopless.irrefl := by
    rintro e (⟨_,h⟩|⟨_,h⟩) <;> exact R.irrefl h

private def NoK4 {n : ℕ} (R : SimpleGraph (Fin n)) : Prop :=
  ∀ a x y z, R.Adj a x → R.Adj a y → R.Adj a z →
    R.Adj x y → R.Adj y z → R.Adj z x → False

private theorem noK4_of_witness {n : ℕ} {G R : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G R) : NoK4 R := by
  intro a x y z hax hay haz hxy hyz hzx
  have toG : ∀ ⦃u v : Fin n⦄, R.Adj u v → G.Adj u v :=
    fun _ _ e => (w.1 e).1
  exact graphCliqueFour_false h4 (toG hax) (toG hay) (toG haz)
    (toG hxy) (toG hyz) (toG hzx)

private theorem conflict_free {n : ℕ} (R : SimpleGraph (Fin n)) (k : NoK4 R)
    (e f g : Fin n × Fin n)
    (he : R.Adj e.1 e.2) (hf : R.Adj f.1 f.2) (hg : R.Adj g.1 g.2)
    (ef : (conflict R).Adj e f) (eg : (conflict R).Adj e g)
    (fg : (conflict R).Adj f g) : False := by
  have ne {x y : Fin n} (a : R.Adj x y) : x ≠ y := fun h => R.irrefl (h ▸ a)
  rcases ef with ⟨a,p⟩|⟨a,p⟩ <;> rcases eg with ⟨b,q⟩|⟨b,q⟩ <;>
    rcases fg with ⟨c,r⟩|⟨c,r⟩
  · exact k _ _ _ _ he (a.symm ▸ hf) (b.symm ▸ hg) p r (R.adj_symm q)
  · exact ne r (a.symm.trans b)
  · exact ne q (a.trans c)
  · exact ne p (b.trans c.symm)
  · exact ne p (b.trans c.symm)
  · exact ne q (a.trans c)
  · exact ne r (a.symm.trans b)
  · exact k _ _ _ _ (R.adj_symm he) (a.symm ▸ R.adj_symm hf)
      (b.symm ▸ R.adj_symm hg) p r (R.adj_symm q)

/- Small triangle-free splitting lemma -/

private theorem minimise {α : Type} (f : α → ℕ) (P : α → Prop) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ c, P c → ¬ f c < f b := by
  suffices ∀ k, ∀ b, P b → f b = k → ∃ d, P d ∧ ∀ c, P c → ¬ f c < f d from
    this _ a ha rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b hb e
    by_cases better : ∃ c, P c ∧ f c < f b
    · obtain ⟨c, hc, lt⟩ := better
      exact ih (f c) (e ▸ lt) c hc rfl
    · exact ⟨b, hb, fun c hc lt => better ⟨c, hc, lt⟩⟩

private theorem gcount_covered {n : ℕ} {S : Fin n → Prop}
    {α : Type} (l : List α) (P : α → Fin n → Prop) (d : ℕ)
    (hc : ∀ x, S x → ∃ i ∈ l, P i x)
    (hb : ∀ i ∈ l, gcount (P i) ≤ d) :
    gcount S ≤ d * l.length := by
  induction l generalizing S with
  | nil =>
    rw [gcount_empty (by intro x hx; obtain ⟨i,hi,_⟩ := hc x hx; cases hi)]
    exact Nat.zero_le _
  | cons i l ih =>
    let T := fun x => ∃ j ∈ l, P j x
    have cover : ∀ x, S x → P i x ∨ T x := by
      intro x hx
      obtain ⟨j,hj,hp⟩ := hc x hx
      rcases List.mem_cons.mp hj with rfl | hm
      · exact Or.inl hp
      · exact Or.inr ⟨j,hm,hp⟩
    have bound := ih (S := T)
      (fun x hx => by obtain ⟨j,hj,hp⟩ := hx; exact ⟨j,hj,hp⟩)
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have head := hb i (List.mem_cons_self ..)
    rw [List.length_cons, Nat.mul_succ]
    have union := gcount_cover_le cover
    omega

private def TriangleFreeOn {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin n → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → ¬ graphTri G x y z

private def Independent {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Fin n → Prop) : Prop :=
  ∀ ⦃x y⦄, A x → A y → ¬ G.Adj x y

private def OneInside {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin n → Prop) (b : Fin n → Bool) : Prop :=
  ∀ ⦃x y z w⦄, S x → S y → G.Adj x y → b x = b y →
    S z → S w → G.Adj z w → b z = b w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

private def Split {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin n → Prop) : Prop :=
  ∃ b, OneInside G S b

private theorem extend_independent {n : ℕ} {G : SimpleGraph (Fin n)}
    {S A : Fin n → Prop}
    (sub : ∀ x, A x → S x) (ind : Independent G A) :
    ∃ B, (∀ x, A x → B x) ∧ (∀ x, B x → S x) ∧ Independent G B ∧
      ∀ x, S x → ¬ B x → ∃ y, B y ∧ G.Adj y x := by
  let P (B : Fin n → Prop) :=
    (∀ x, A x → B x) ∧ (∀ x, B x → S x) ∧ Independent G B
  obtain ⟨B, ⟨ab,bs,ib⟩, least⟩ := minimise
    (fun B => gcount (fun x => ¬ B x)) P A ⟨fun _ h => h, sub, ind⟩
  refine ⟨B, ab, bs, ib, ?_⟩
  intro x sx bx
  apply Classical.byContradiction
  intro none
  let C := fun y => y = x ∨ B y
  apply least C
  · refine ⟨fun y h => Or.inr (ab y h), ?_, ?_⟩
    · rintro y (rfl|h)
      · exact sx
      · exact bs y h
    · rintro i j (rfl|hi) (rfl|hj) e
      · exact G.irrefl e
      · exact none ⟨j, hj, G.adj_symm e⟩
      · exact none ⟨i, hi, e⟩
      · exact ib hi hj e
  · exact gcount_lt (S := fun y => ¬ C y) (T := fun y => ¬ B y)
      (fun _ h hb => h (Or.inr hb)) x bx (fun h => h (Or.inl rfl))

private theorem adj_ne {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (e : G.Adj x y) : x ≠ y :=
  fun eq => G.irrefl (eq ▸ e)

private theorem three {n : ℕ} {R : Fin n → Prop} {x y z : Fin n}
    (hx : R x) (hy : R y) (hz : R z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    3 ≤ gcount R ∧ (gcount R ≤ 3 → ∀ t, R t → t = x ∨ t = y ∨ t = z) := by
  let B := fun t : Fin n => t = x ∨ t = y
  let C := fun t : Fin n => B t ∨ t = z
  have ab : gcount (fun t : Fin n => t = x) < gcount B :=
    gcount_lt (fun _ h => Or.inl h) y (Or.inr rfl) (Ne.symm xy)
  rw [gcount_singleton] at ab
  have bc : gcount B < gcount C :=
    gcount_lt (fun _ h => Or.inl h) z (Or.inr rfl)
      (fun h => h.elim (Ne.symm xz) (Ne.symm yz))
  have sub : ∀ t, C t → R t := by
    rintro t ((rfl|rfl)|rfl) <;> assumption
  have cr := gcount_mono sub
  refine ⟨by omega, ?_⟩
  intro small t ht
  apply Classical.byContradiction
  intro miss
  have lt := gcount_lt sub t ht (fun h => miss (or_assoc.mp h))
  omega

private theorem path_of_no_split {n : ℕ} {G : SimpleGraph (Fin n)}
    {S R : Fin n → Prop} (bad : ¬ Split G S) (small : gcount R ≤ 3)
    (b : Fin n → Bool)
    (loc : ∀ ⦃x y⦄, S x → S y → G.Adj x y → b x = b y → R x ∧ R y) :
    ∃ x y z, R x ∧ R y ∧ R z ∧ G.Adj y x ∧ G.Adj y z ∧ x ≠ z := by
  apply Classical.byContradiction
  intro no
  have uniq {x y z} (hx : R x) (hy : R y) (hz : R z)
      (yx : G.Adj y x) (yz : G.Adj y z) : x = z :=
    Classical.byContradiction fun ne => no ⟨x,y,z,hx,hy,hz,yx,yz,ne⟩
  apply bad
  refine ⟨b, ?_⟩
  intro x y z w sx sy xy a sz sw zw d
  obtain ⟨hx,hy⟩ := loc sx sy xy a
  obtain ⟨hz,hw⟩ := loc sz sw zw d
  by_cases xz : x = z
  · subst z
    exact Or.inl ⟨rfl, uniq hy hx hw xy zw⟩
  by_cases yz : y = z
  · subst z
    exact Or.inr ⟨uniq hx hy hw (G.adj_symm xy) zw, rfl⟩
  rcases (three hx hy hz (adj_ne xy) xz yz).2 small w hw with rfl | rfl | rfl
  · exact Or.inr ⟨rfl, uniq hy hx hz xy (G.adj_symm zw)⟩
  · exact Or.inl ⟨uniq hx hy hz (G.adj_symm xy) (G.adj_symm zw), rfl⟩
  · exact (G.irrefl zw).elim

private theorem move_middle {n : ℕ} {G : SimpleGraph (Fin n)}
    {S A R : Fin n → Prop} (tf : TriangleFreeOn G S)
    (sa : ∀ t, A t → S t) (ind : Independent G A)
    (sr : ∀ t, R t → S t ∧ ¬ A t) (small : gcount R ≤ 3)
    (loc : ∀ ⦃u v⦄, S u → S v → G.Adj u v → ¬ A u → ¬ A v → R u ∧ R v)
    {x y z : Fin n} (hx : R x) (hy : R y) (hz : R z)
    (yx : G.Adj y x) (yz : G.Adj y z) (xz : x ≠ z)
    (cap : gcount (fun t => S t ∧ G.Adj y t) ≤ 3) : Split G S := by
  have allR := (three hx hy hz (Ne.symm (adj_ne yx)) xz (adj_ne yz)).2 small
  have nonedge : ¬ G.Adj x z := fun e =>
    tf y x z (sr y hy).1 (sr x hx).1 (sr z hz).1 ⟨yx, e, G.adj_symm yz⟩
  have unique {u v} (au : A u) (av : A v) (yu : G.Adj y u) (yv : G.Adj y v) : u = v := by
    let N := fun t => S t ∧ G.Adj y t
    have xu : x ≠ u := fun e => (sr x hx).2 (e.symm ▸ au)
    have zu : z ≠ u := fun e => (sr z hz).2 (e.symm ▸ au)
    have h := (three (R := N) ⟨(sr x hx).1, yx⟩ ⟨(sr z hz).1, yz⟩ ⟨sa u au, yu⟩
      xz xu zu).2 cap v ⟨sa v av, yv⟩
    rcases h with rfl | rfl | e
    · exact ((sr _ hx).2 av).elim
    · exact ((sr _ hz).2 av).elim
    · exact e.symm
  let b := fun t => decide (t = y ∨ A t)
  have arm {u v} (su : S u) (sv : S v) (e : G.Adj u v) (eq : b u = b v) :
      (u = y ∧ A v) ∨ (v = y ∧ A u) := by
    have same : (u = y ∨ A u) ↔ (v = y ∨ A v) := decide_eq_decide.mp eq
    by_cases uy : u = y
    · exact Or.inl ⟨uy, (same.mp (.inl uy)).resolve_left
        (fun vy => adj_ne e (uy.trans vy.symm))⟩
    by_cases vy : v = y
    · exact Or.inr ⟨vy, (same.mpr (.inl vy)).resolve_left uy⟩
    have na : ¬ A u := fun au => ind au ((same.mp (.inr au)).resolve_left vy) e
    have nb : ¬ A v := fun av => na ((same.mpr (.inr av)).resolve_left uy)
    obtain ⟨ru,rv⟩ := loc su sv e na nb
    have ends {t} (rt : R t) (ne : t ≠ y) : t = x ∨ t = z :=
      (allR t rt).imp_right (fun h => h.resolve_left ne)
    rcases ends ru uy with rfl|rfl <;> rcases ends rv vy with rfl|rfl
    · exact (G.irrefl e).elim
    · exact (nonedge e).elim
    · exact (nonedge (G.adj_symm e)).elim
    · exact (G.irrefl e).elim
  refine ⟨b, ?_⟩
  intro i j k l si sj ij a sk sl kl d
  rcases arm si sj ij a with ⟨rfl,aj⟩|⟨rfl,ai⟩ <;>
    rcases arm sk sl kl d with ⟨rfl,al⟩|⟨rfl,ak⟩
  · exact Or.inl ⟨rfl, unique aj al ij kl⟩
  · exact Or.inr ⟨rfl, unique aj ak ij (G.adj_symm kl)⟩
  · exact Or.inr ⟨unique ai al (G.adj_symm ij) kl, rfl⟩
  · exact Or.inl ⟨unique ai ak (G.adj_symm ij) (G.adj_symm kl), rfl⟩

private theorem split_of_le_seven {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Fin n → Prop} (tf : TriangleFreeOn G S) (seven : gcount S ≤ 7) :
    Split G S := by
  by_cases edge : ∃ i j, S i ∧ S j ∧ G.Adj i j
  case neg =>
    refine ⟨fun _ => false, ?_⟩
    intro x y z w sx sy xy hxy sz sw zw hzw
    exact (edge ⟨x,y,sx,sy,xy⟩).elim
  obtain ⟨i,j,si,sj,ij⟩ := edge
  let N := fun v x => S x ∧ G.Adj v x
  obtain ⟨v,sv,maximal⟩ := minimise (fun t => n - gcount (N t)) S i si
  have maxdeg (t : Fin n) (st : S t) : gcount (N t) ≤ gcount (N v) := by
    have bound := gcount_mono (A := N t) (B := fun _ => True) (fun _ _ => trivial)
    rw [gcount_all] at bound
    have h := maximal t st
    omega
  have independent : Independent G (N v) :=
    fun x y hx hy xy => tf v x y sv hx.1 hy.1 ⟨hx.2, xy, G.adj_symm hy.2⟩
  obtain ⟨A,na,sa,ind,dom⟩ := extend_independent (S := S) (fun _ h => h.1) independent
  let B := fun t => S t ∧ ¬ A t
  have vb : B v := by
    refine ⟨sv, ?_⟩
    intro av
    have zero := gcount_empty (A := N v) (fun x hx => ind av (na x hx) hx.2)
    have pos := gcount_mono (A := fun t => t = j) (B := N i)
      (fun t e => e.symm ▸ (show N i j from ⟨sj,ij⟩))
    rw [gcount_singleton] at pos
    have := maxdeg i si
    omega
  have sum := gcount_disjoint_le (S := A) (T := B) (U := S) sa
    (fun _ h => h.1) (fun _ a b => b.2 a)
  have bound (t : Fin n) (st : S t) : gcount (N t) ≤ gcount A :=
    Nat.le_trans (maxdeg t st) (gcount_mono na)
  have four : gcount B ≤ 4 := by
    by_cases big : 3 ≤ gcount A
    · omega
    let L := (List.finRange n).filter fun x => decide (A x)
    have mem (x : Fin n) : x ∈ L ↔ A x := by simp [L]
    have cover := gcount_covered (S := B) L N 2 (by
      intro x hx
      obtain ⟨y,ay,yx⟩ := dom x hx.1 hx.2
      exact ⟨y, (mem y).mpr ay, hx.1, yx⟩) (by
      intro y hy
      have := bound y (sa y ((mem y).mp hy))
      omega)
    change gcount B ≤ 2 * gcount A at cover
    omega
  let R := fun t => B t ∧ t ≠ v
  have rlt : gcount R < gcount B :=
    gcount_lt (fun _ h => h.1) v vb (fun h => h.2 rfl)
  have small : gcount R ≤ 3 := by omega
  have loc : ∀ ⦃x y⦄, S x → S y → G.Adj x y → ¬ A x → ¬ A y → R x ∧ R y := by
    intro x y sx sy xy ax ay
    refine ⟨⟨⟨sx,ax⟩,?_⟩, ⟨⟨sy,ay⟩,?_⟩⟩
    · intro rfl
      exact ay (na y ⟨sy,xy⟩)
    · intro rfl
      exact ax (na x ⟨sx,G.adj_symm xy⟩)
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,z,hx,hy,hz,yx,yz,xz⟩ :=
    path_of_no_split bad small (fun t => decide (A t)) (by
      intro x y sx sy xy eq
      have iff : A x ↔ A y := decide_eq_decide.mp eq
      exact loc sx sy xy (fun ax => ind ax (iff.mp ax) xy)
        (fun ay => ind (iff.mpr ay) ay xy))
  have size := (three hx hy hz (Ne.symm (adj_ne yx)) xz (adj_ne yz)).1
  have d := bound y hy.1.1
  exact bad (move_middle tf sa ind (fun _ h => h.1) small loc hx hy hz yx yz xz
    (show gcount (N y) ≤ 3 by omega))

/- Generic crossing cut -/

private abbrev Paint {n : ℕ} := Fin n → Fin n → Bool

private def pullSimple {α β : Type} (G : SimpleGraph α) (f : β → α) :
    SimpleGraph β where
  Adj x y := G.Adj (f x) (f y)
  symm.symm := fun _ _ h => G.adj_symm h
  loopless.irrefl := fun _ h => G.irrefl h

private theorem orient {n : ℕ} {H : SimpleGraph (Fin n)}
    {c : Fin n → Fin n → Bool}
    (sym : ∀ i j, c i j = c j i) (s : Split H (fun _ => True)) :
    ∃ d : Fin n → Bool, ∀ i j, H.Adj i j →
      ¬ (d i = c i j ∧ c i j = d j) := by
  obtain ⟨b, one⟩ := s
  by_cases h : ∃ i j, H.Adj i j ∧ b i = c i j ∧ c i j = b j
  · obtain ⟨i,j,ij,u,v⟩ := h
    refine ⟨fun i => !(b i), ?_⟩
    rintro x y xy ⟨p,q⟩
    have eq : b x = b y := by simpa using p.trans q
    rcases one trivial trivial xy eq trivial trivial ij (u.trans v) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have bad : (!b x) = b x := p.trans u.symm
      cases e : b x <;> simp [e] at bad
    · have bad : (!b x) = b x := p.trans ((sym x y).trans v)
      cases e : b x <;> simp [e] at bad
  · exact ⟨b, fun i j ij bad => h ⟨i,j,ij,bad⟩⟩

private def label {n : ℕ} (c : Paint (n := n)) (e f : Fin n × Fin n) :=
  if e.1 = f.1 then c e.2 f.2 else c e.1 f.1

private theorem extend {n : ℕ} {R : SimpleGraph (Fin n)} {S : Fin n → Prop}
    (k : NoK4 R) (small : mass R S (complement S) < 8)
    (c : Paint (n := n)) (sym : ∀ x y, c x y = c y x) :
    ∃ d : Fin n × Fin n → Bool, ∀ e f, e ∈ positions R S → f ∈ positions R S →
      (conflict R).Adj e f → ¬ (d e = label c e f ∧ label c e f = d f) := by
  classical
  let L := positions R S
  let H := pullSimple (conflict R) L.get
  have sm : gcount (fun _ : Fin L.length => True) ≤ 7 := by
    rw [gcount_all]
    change (positions R S).length ≤ 7
    have := positions_length R S
    omega
  have tf : TriangleFreeOn H (fun _ => True) := by
    have edge (i : Fin L.length) : R.Adj (L.get i).1 (L.get i).2 :=
      (positions_mem.mp (L.get_mem i)).2.2
    intro i j l _ _ _ t
    exact conflict_free R k _ _ _ (edge i) (edge j) (edge l)
      t.1 (H.adj_symm t.2.2) t.2.1
  have lsym (e f : Fin n × Fin n) : label c e f = label c f e := by
    by_cases h : e.1 = f.1
    · simp only [label, if_pos h, if_pos h.symm, sym e.2 f.2]
    · simp only [label, if_neg h, if_neg (Ne.symm h), sym e.1 f.1]
  obtain ⟨a, ok⟩ := orient (fun i j => lsym (L.get i) (L.get j))
    (split_of_le_seven tf sm)
  let ix (e : Fin n × Fin n) (h : e ∈ L) := Classical.choose (List.mem_iff_get.mp h)
  have atix (e : Fin n × Fin n) (h : e ∈ L) : L.get (ix e h) = e :=
    Classical.choose_spec (List.mem_iff_get.mp h)
  refine ⟨fun e => if h : e ∈ L then a (ix e h) else false, ?_⟩
  intro e f he hf ef
  have adj : H.Adj (ix e he) (ix f hf) := by
    change (conflict R).Adj (L.get _) (L.get _)
    rw [atix e he, atix f hf]
    exact ef
  change e ∈ L at he
  change f ∈ L at hf
  simp only [dif_pos he, dif_pos hf]
  simpa only [atix] using ok _ _ adj

private theorem shore {n : ℕ} {R : SimpleGraph (Fin n)} {S : Fin n → Prop}
    (m : Minimal R) (b : ∃ x, support R x ∧ ¬ S x) :
    GraphColourable (restrictGraph R S) := by
  obtain ⟨x, ⟨_, e⟩, h⟩ := b
  exact m.2 (restrictGraph R S) (fun _ _ a => a.1)
    (fun sub => h (sub e).2.1)

private theorem join {n : ℕ} {R : SimpleGraph (Fin n)} {S : Fin n → Prop}
    (k : NoK4 R) (small : mass R S (complement S) < 8)
    (a : GraphColourable (restrictGraph R S))
    (b : GraphColourable (restrictGraph R (complement S))) :
    GraphColourable R := by
  obtain ⟨l, hl⟩ := a
  obtain ⟨r, hr⟩ := b
  let c : Paint (n := n) := fun x y => if S x ∧ S y then l x y else r x y
  have cs (x y) : c x y = c y x := by
    by_cases h : S x <;> by_cases i : S y <;> simp [c, h, i, hl.1 x y, hr.1 x y]
  obtain ⟨d, hd⟩ := extend k small c cs
  let f : Paint (n := n) := fun x y =>
    if S x then (if S y then c x y else d (x, y))
    else if S y then d (y, x) else c x y
  have fs (x y) : f x y = f y x := by
    by_cases h : S x <;> by_cases i : S y <;> simp [f, h, i, cs x y]
  have left (x y z : Fin n) (xy : R.Adj x y) (yz : R.Adj y z) (zx : R.Adj z x)
      (hx : S x) (hy : ¬ S y) (hz : ¬ S z) :
      ¬ (f x y = f y z ∧ f y z = f z x) := by
    simpa only [f, if_pos hx, if_neg hy, if_neg hz, label, if_true] using
      hd (x, y) (x, z) (positions_mem.mpr ⟨hx, hy, xy⟩)
        (positions_mem.mpr ⟨hx, hz, R.adj_symm zx⟩) (.inl ⟨rfl, yz⟩)
  have right (x y z : Fin n) (xy : R.Adj x y) (yz : R.Adj y z) (zx : R.Adj z x)
      (hx : ¬ S x) (hy : S y) (hz : S z) :
      ¬ (f x y = f y z ∧ f y z = f z x) := by
    have ne : y ≠ z := fun h => R.irrefl (h ▸ yz)
    simpa only [f, if_neg hx, if_pos hy, if_pos hz, label, if_neg ne] using
      hd (y, x) (z, x) (positions_mem.mpr ⟨hy, hx, R.adj_symm xy⟩)
        (positions_mem.mpr ⟨hz, hx, zx⟩) (.inr ⟨rfl, yz⟩)
  refine ⟨f, fs, ?_⟩
  rintro x y z xy yz zx ⟨p, q⟩
  have t := (p.trans q).symm
  by_cases hx : S x <;> by_cases hy : S y <;> by_cases hz : S z
  · apply hl.2 x y z ⟨xy, hx, hy⟩ ⟨yz, hy, hz⟩ ⟨zx, hz, hx⟩
    simpa [f, c, hx, hy, hz] using And.intro p q
  · exact right z x y zx xy yz hz hx hy ⟨t, p⟩
  · exact right y z x yz zx xy hy hz hx ⟨q, t⟩
  · exact left x y z xy yz zx hx hy hz ⟨p, q⟩
  · exact right x y z xy yz zx hx hy hz ⟨p, q⟩
  · exact left y z x yz zx xy hy hz hx ⟨q, t⟩
  · exact left z x y zx xy yz hz hx hy ⟨t, p⟩
  · apply hr.2 x y z ⟨xy, hx, hy⟩ ⟨yz, hy, hz⟩ ⟨zx, hz, hx⟩
    simpa [f, c, hx, hy, hz] using And.intro p q

/-- The generic cut-eight bound: every witness in a `K₄`-free host has crossing
mass at least eight across any splitting of its support. -/
theorem cutEight_of_free {n : ℕ} {G R : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G R) (S : Fin n → Prop)
    (a : ∃ x, support R x ∧ S x) (b : ∃ x, support R x ∧ ¬ S x) :
    8 ≤ mass R S (complement S) := by
  have k := noK4_of_witness h4 w
  obtain ⟨x,hx,s⟩ := a
  exact Int.le_of_not_gt fun small => w.2.1
    (join k small (shore w.2 b) (shore w.2 ⟨x,hx,fun h => h s⟩))

end CutAux

/-- Explicit cut-eight obligation: a witness cannot be split into two
nonempty supported shores with crossing mass below `8`. -/
def CutEight {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (R : SimpleGraph (Fin n)), Witness G R → ∀ S : Fin n → Prop,
    (∃ x : Fin n, support R x ∧ S x) →
    (∃ x : Fin n, support R x ∧ ¬ S x) →
    8 ≤ mass R S (complement S)

/-- Parametric cut-eight transfer from the explicit cut obligation. -/
theorem cutEight {n : ℕ} {G R : SimpleGraph (Fin n)}
    (_h4 : G.CliqueFree 4) (cut : CutEight G) (w : Witness G R)
    (S : Fin n → Prop)
    (a : ∃ x : Fin n, support R x ∧ S x)
    (b : ∃ x : Fin n, support R x ∧ ¬ S x) :
    8 ≤ mass R S (complement S) :=
  cut R w S a b

/-- The explicit cut-eight obligation is discharged for every `K₄`-free host:
the crossing mass of any supported split of a witness is at least eight. -/
theorem cutEight_free {n : ℕ} {G R : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G R)
    (S : Fin n → Prop)
    (a : ∃ x : Fin n, support R x ∧ S x)
    (b : ∃ x : Fin n, support R x ∧ ¬ S x) :
    8 ≤ mass R S (complement S) :=
  CutAux.cutEight_of_free h4 w S a b

/-- Unconditional `CutEight` obligation for a `K₄`-free host. -/
theorem cutEight_all {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) :
    CutEight G :=
  fun _R w S a b => cutEight_free h4 w S a b

/-- Crossing gain: an omitted supported vertex on the `R` side forces at least
eight units of excess increase in the inherited graph. -/
theorem crossingGain {n : ℕ} {G Q R : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (wr : Witness G R) {S : Fin n → Prop}
    (q : Sub Q (inherited G S)) (r : Sub R (inherited G S))
    (floor : ∀ v : Fin n, S v → 8 ≤ graphDegree (inherited G S) v)
    (room : gcount S < order Q + order R)
    (off : ∃ x : Fin n, support R x ∧ ¬ support Q x) :
    exc Q + 8 ≤ exc (inherited G S) := by
  have meet : ∃ v : Fin n, support R v ∧ support Q v := by
    apply Classical.byContradiction
    intro disjoint
    have hsubQ : Supported Q S := (sub_inherited_iff.mp q).2
    have hsubR : Supported R S := (sub_inherited_iff.mp r).2
    have hdisj : order Q + order R ≤ gcount S := by
      rw [order_support_eq, order_support_eq]
      apply gcount_disjoint_le (U := S)
      · intro x hx
        exact hsubQ x hx
      · intro x hx
        exact hsubR x hx
      · intro x hx hR
        exact disjoint ⟨x, hR, hx⟩
    omega
  have bound : 8 ≤ mass R (support Q) (complement (support Q)) :=
    cutEight_free h4 wr (support Q) meet off
  have floorH : MinEight (inherited G S) := fun v hv => by
    obtain ⟨y, hy⟩ := hv
    exact floor v hy.2.1
  have charge := crossingCharge (H := inherited G S) (Q := Q) (R := R)
    floorH q r
  omega

/- ### Spanning, deletion, and live transfers -/

/-- Pointwise individual fourteen-excess floor. -/
def Individual14 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → 14 ≤ exc Q

/-- Support equality for a witness: no active vertex is omitted when the
`J G` excess is at most `20` and the individual fourteen floor holds. -/
theorem support_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (_fl : OrderFloor G 27) (gain : ProperGain G) (low : Individual14 G)
    (e : exc (J G) ≤ 20) :
    ∀ Q : SimpleGraph (Fin n), Witness G Q → support Q = active G := by
  intro Q w
  funext v
  apply propext
  constructor
  · intro hv
    exact support_sub_active w hv
  · intro hv
    by_contra nv
    have hlt : order Q < supportSize G := by
      rw [order_support_eq, supportSize_eq_gcount_active]
      exact gcount_lt (S := support Q) (T := active G)
        (fun x hx => support_sub_active w hx) v hv nv
    have hgain := gain Q w hlt
    have hl := low Q w
    omega

/-- Parametric spanning transfer (`LowerDensity.span`). -/
theorem span {n : ℕ} {G : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27) (gain : ProperGain G) (low : Individual14 G)
    (e : exc (J G) ≤ 20) :
    ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q = supportSize G := by
  intro Q w
  have hs := support_eq fl gain low e Q w
  rw [order_support_eq, supportSize_eq_gcount_active, hs]

/-- Parametric deletion of an active vertex (`LowerDensity.deleteActive`). -/
theorem deleteActive {n : ℕ} {G : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27) (gain : ProperGain G)
    (low : Individual14 G) (e : exc (J G) ≤ 20) {x : Fin n} (hx : active G x) :
    GraphColourable (inherited G (fun y => y ≠ x)) := by
  apply (colourable_compl_iff_hit (D := fun y => y = x)).mpr
  intro Q w
  refine ⟨x, ?_, rfl⟩
  rw [support_eq fl gain low e Q w]
  exact hx

/-- Parametric `span24`: below `exc (J G) ≤ 24`, every witness spans the
active support. -/
theorem span24 {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27) (rank : RankBound G 26 31 18 64 102)
    (large : LargeTests G) (gain : ProperGain G)
    (e : exc (J G) ≤ 24) (w : Witness G Q) :
    support Q = active G := by
  funext v
  apply propext
  constructor
  · intro hv
    exact support_sub_active w hv
  · intro hv
    by_contra nv
    have hlt : order Q < supportSize G := by
      rw [order_support_eq, supportSize_eq_gcount_active]
      exact gcount_lt (S := support Q) (T := active G)
        (fun x hx => support_sub_active w hx) v hv nv
    have hgain := gain Q w hlt
    have hi := individual18 fl rank large w
    omega

/-- Parametric `delete24`: below `exc (J G) ≤ 24`, deleting an active vertex
is colourable. -/
theorem delete24 {n : ℕ} {G : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102) (large : LargeTests G)
    (gain : ProperGain G) (e : exc (J G) ≤ 24)
    {x : Fin n} (hx : active G x) :
    GraphColourable (inherited G (fun y => y ≠ x)) := by
  apply (colourable_compl_iff_hit (D := fun y => y = x)).mpr
  intro Q w
  refine ⟨x, ?_, rfl⟩
  rw [span24 fl rank large gain e w]
  exact hx

/-- Parametric `skipMiddle` (`Lower33.skipMiddle` / `LowerDensity.skipMiddle`). -/
theorem skipMiddle {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (rank : RankBound G 26 31 18 64 102)
    (e : exc (J G) ≤ 18)
    (spanAll : ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q = supportSize G)
    (bad : ¬ Erdos151.General.Colourable G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G := by
  obtain ⟨R, w⟩ := (Erdos151.GeneralLower.noncolourable_iff_witness).mp bad
  have hsp := spanAll R w
  have heR : exc R ≤ (18 : ℤ) := Int.le_trans (exc_le h4 w) e
  by_cases hmid : 29 ≤ supportSize G ∧ supportSize G ≤ 31
  · have hlo : 26 ≤ order R := by omega
    have hhi : order R ≤ 31 := by omega
    have hrank := rank R w hlo hhi heR
    have hspInt : (order R : ℤ) = (supportSize G : ℤ) := by exact_mod_cast hsp
    have hmidLo : (29 : ℤ) ≤ (supportSize G : ℤ) := by exact_mod_cast hmid.1
    have hmidHi : (supportSize G : ℤ) ≤ 31 := by exact_mod_cast hmid.2
    omega
  · omega

/-- Minimum degree on the live inherited graph at a live vertex. -/
theorem live_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) {Y : Fin n → Prop} {v : Fin n}
    (hv : live G Y v) :
    8 ≤ graphDegree (inherited G (live G Y)) v := by
  obtain ⟨Q, w, s, hQv⟩ := hv
  obtain ⟨y, hy⟩ := hQv
  have hdegQ : 8 ≤ graphDegree Q v := witnessDegree h4 w hy
  have sub : Sub Q (inherited G (live G Y)) := liveInside w s
  exact Nat.le_trans hdegQ (graphDegree_mono sub v)

/- ## Parametric discharge of the five former `Local` fields -/

section LocalEnergy

variable {n : ℕ}

theorem minimal_two_triangles {Q : SimpleGraph (Fin n)} (m : Minimal Q)
    {x y : Fin n} (e : Q.Adj x y) :
    ∃ u v : Fin n, u ≠ v ∧ Q.Adj x u ∧ Q.Adj y u ∧
      Q.Adj x v ∧ Q.Adj y v := by
  have hm : Erdos151.Order67.Reduction.Minimal (toOrderGraph Q) :=
    (minimal_iff_orderMinimal).mp m
  have h := Erdos151.Order67.Reduction.Minimal.two_triangles hm
    (show (toOrderGraph Q).adj x y from e)
  obtain ⟨u, v, ne, xu, yu, xv, yv⟩ := h
  exact ⟨u, v, ne, xu, yu, xv, yv⟩

theorem twelve_of_witness {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) : 12 ≤ order Q := by
  have edge : ∃ x y : Fin n, Q.Adj x y := by
    apply Classical.byContradiction
    intro none
    apply w.2.1
    refine ⟨fun _ _ => false, fun _ _ => rfl, ?_⟩
    intro i j k hij _ _
    exact (none ⟨i, j, hij⟩).elim
  obtain ⟨x, y, xy⟩ := edge
  obtain ⟨z, _, _, xz, yz, _⟩ := minimal_two_triangles w.2 xy
  have toG : ∀ {a b : Fin n}, Q.Adj a b → G.Adj a b :=
    fun h => (w.1 h).1
  have bound :
      total (fun t => keep (Q.Adj x t) 1 + keep (Q.Adj y t) 1 +
        keep (Q.Adj z t) 1) ≤
        total (fun t => keep (support Q t) 2) := by
    apply total_le
    intro t
    by_cases ht : support Q t
    · have no : Q.Adj x t → Q.Adj y t → Q.Adj z t → False := by
        intro ax ay az
        exact graphCliqueFour_false h4
          (toG ax).symm (toG ay).symm (toG az).symm
          (toG xy) (toG yz) (toG xz).symm
      simp only [keep, if_pos ht]
      split <;> split <;> split <;> first
        | omega
        | exact (no (by assumption) (by assumption) (by assumption)).elim
    · have off : ∀ v, ¬ Q.Adj v t := fun v e => ht ⟨v, Q.adj_symm e⟩
      simp [keep, ht, off]
  rw [total_add, total_add, total_indicator, total_indicator, total_indicator]
    at bound
  have h2 : total (fun t => keep (support Q t) 2) =
      2 * (gcount (support Q) : ℤ) := by
    have hcongr : (fun t : Fin n => keep (support Q t) 2) =
        (fun t : Fin n => 2 * keep (support Q t) 1) := by
      funext t
      by_cases ht : support Q t <;> simp [keep, ht]
    rw [hcongr, total_mul, total_indicator]
  rw [h2] at bound
  have a : 8 ≤ graphDegree Q x := witnessDegree h4 w xy
  have b : 8 ≤ graphDegree Q y := witnessDegree h4 w (Q.adj_symm xy)
  have c : 8 ≤ graphDegree Q z := witnessDegree h4 w (Q.adj_symm xz)
  change (graphDegree Q x : ℤ) + (graphDegree Q y : ℤ) +
    (graphDegree Q z : ℤ) ≤ 2 * (order Q : ℤ) at bound
  change 12 ≤ order Q
  omega

/-- Total weight on the vertices outside a predicate. -/
noncomputable def lost (Q : SimpleGraph (Fin n))
    (S : Fin n → Prop) : ℤ :=
  total (fun v => keep (¬ S v) (weight Q v))

theorem lost_nonneg {Q : SimpleGraph (Fin n)}
    (eight : MinEight Q) (S : Fin n → Prop) : 0 ≤ lost Q S := by
  rw [← total_zero]
  apply total_le
  intro v
  by_cases h : support Q v
  · have := eight v h
    by_cases s : S v <;> simp [keep, weight, h, s] <;> omega
  · have hdeg : graphDegree Q v = 0 := support_ne_zero_of_not h
    simp [keep, weight, h, hdeg]

theorem lost_subgraph {Q R : SimpleGraph (Fin n)}
    (eight : MinEight R) (sub : Sub Q R)
    (S : Fin n → Prop) (off : ∀ v, support Q v → ¬ S v) :
    exc Q ≤ lost R S := by
  unfold lost
  rw [← sum_weight Q]
  apply total_le
  intro v
  by_cases h : support Q v
  · have t : support R v := by
      obtain ⟨y, e⟩ := h
      exact ⟨y, sub e⟩
    have hwQ : weight Q v = (graphDegree Q v : ℤ) - 8 := by
      unfold weight
      simp [keep, h]
    have hwR : weight R v = (graphDegree R v : ℤ) - 8 := by
      unfold weight
      simp [keep, t]
    have hkeep : keep (¬ S v) (weight R v) = weight R v := by
      simp [keep, off v h]
    rw [hwQ, hkeep, hwR]
    have hmono := graphDegree_mono sub v
    omega
  · have hdeg : graphDegree Q v = 0 := support_ne_zero_of_not h
    have hwQ : weight Q v = 0 := by
      unfold weight
      simp [keep, h, hdeg]
    rw [hwQ]
    unfold weight keep
    by_cases t : support R v
    · have hr := eight v t
      by_cases s : ¬ S v <;> simp [t, s] <;> omega
    · have hdegR : graphDegree R v = 0 := support_ne_zero_of_not t
      simp [t, hdegR]

theorem degree_restrict_add_into (Q : SimpleGraph (Fin n))
    (S : Fin n → Prop) {x : Fin n} (hx : S x) :
    graphDegree (restrictGraph Q S) x + into Q (complement S) x =
      graphDegree Q x := by
  let A : Fin n → Prop := fun y => Q.Adj x y ∧ S y
  let B : Fin n → Prop := fun y => complement S y ∧ Q.Adj x y
  let C : Fin n → Prop := fun y => Q.Adj x y
  have hpartition : gcount C = gcount A + gcount B := by
    apply gcount_partition2
    · intro y hy
      by_cases sy : S y
      · exact Or.inl ⟨hy, sy⟩
      · exact Or.inr ⟨fun h => sy h, hy⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
    · intro y hy hyb
      exact hyb.1 hy.2
  have hA : graphDegree (restrictGraph Q S) x = gcount A := by
    unfold graphDegree gcount graphSupport restrictGraph
    apply congrArg Finset.card
    ext y
    simp [A, hx]
  have hB : into Q (complement S) x = gcount B := rfl
  have hC : graphDegree Q x = gcount C := by
    unfold graphDegree gcount graphSupport
    rfl
  omega

theorem exact_drop (Q : SimpleGraph (Fin n))
    (S : Fin n → Prop)
    (stay : ∀ x, S x → support Q x → support (restrictGraph Q S) x) :
    exc Q = exc (restrictGraph Q S) + mass Q S (complement S) + lost Q S := by
  have hQ : exc Q = total (weight Q) := (sum_weight Q).symm
  have hR : exc (restrictGraph Q S) =
      total (weight (restrictGraph Q S)) := (sum_weight _).symm
  rw [hQ, hR]
  unfold mass lost
  rw [← total_add, ← total_add]
  apply total_congr
  intro x
  by_cases sx : S x
  · have sup : support (restrictGraph Q S) x ↔ support Q x := by
      constructor
      · rintro ⟨y, e⟩; exact ⟨y, e.1⟩
      · intro h; exact stay x sx h
    have degsplit := degree_restrict_add_into Q S sx
    have hdegInt : (graphDegree Q x : ℤ) =
        (graphDegree (restrictGraph Q S) x : ℤ) +
          (into Q (complement S) x : ℤ) := by
      exact_mod_cast degsplit.symm
    have hsuppIf : (if support (restrictGraph Q S) x then (1 : ℤ) else 0) =
        (if support Q x then (1 : ℤ) else 0) := by
      by_cases h : support Q x
      · have h' : support (restrictGraph Q S) x := sup.mpr h
        simp [h, h']
      · have h' : ¬ support (restrictGraph Q S) x := fun hc => h (sup.mp hc)
        simp [h, h']
    unfold weight keep
    rw [hsuppIf]
    simp only [if_pos sx, if_neg (not_not_intro sx), add_zero, zero_add]
    omega
  · have no : ¬ ∃ y : Fin n, (restrictGraph Q S).Adj x y := by
      rintro ⟨y, e⟩; exact sx e.2.1
    have deg0 : graphDegree (restrictGraph Q S) x = 0 := by
      unfold graphDegree
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro y _ hy
      exact no ⟨y, hy⟩
    have hsup0 : ¬ support (restrictGraph Q S) x := by
      intro h
      obtain ⟨y, e⟩ := h
      exact no ⟨y, e⟩
    unfold weight keep
    simp [sx, hsup0, deg0]

theorem live_all (G : SimpleGraph (Fin n)) :
    live G (fun _ : Fin n => True) = active G := by
  funext x
  apply propext
  constructor
  · rintro ⟨Q, w, _, hx⟩
    exact ⟨Q, w, hx⟩
  · rintro ⟨Q, w, hx⟩
    exact ⟨Q, w, fun _ _ => trivial, hx⟩

theorem J_eq_liveJ_all (G : SimpleGraph (Fin n)) :
    J G = liveJ G (fun _ : Fin n => True) := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  unfold J liveJ inherited restrictGraph
  simp only [live_all]

theorem witness_eight {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (tests : LocalTests G) (w : Witness G Q) :
    8 ≤ exc Q := by
  by_cases small : order Q ≤ 37
  · have twelve := twelve_of_witness h4 w
    have den := individual w (tests Q w) small
    have even := even_exc Q
    omega
  · have weak := weakPrice w (tests Q w)
    omega

theorem energy_contains {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) {P : Fin n → Prop}
    (w : Witness G Q) (s : Supported Q P) :
    exc Q ≤ exc (liveJ G P) := by
  let R := liveJ G P
  have edge : Sub Q R := liveInside w s
  have eight : MinEight R := fun v hv => by
    rw [support_liveJ_iff] at hv
    exact live_degree h4 hv
  have bill := lost_subgraph eight edge (fun _ : Fin n => False)
    (fun _ _ h => h)
  have hlost : lost R (fun _ : Fin n => False) = exc R := by
    unfold lost
    rw [← sum_weight R]
    apply total_congr
    intro v
    simp [keep]
  rw [hlost] at bill
  exact bill

theorem energy_erase {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (tests : LocalTests G) (P : Fin n → Prop)
    {x : Fin n} (hx : live G P x) :
    exc (liveJ G (fun y => P y ∧ y ≠ x)) + 8 ≤ exc (liveJ G P) := by
  let U := live G P
  let S := live G (fun y => P y ∧ y ≠ x)
  let R := liveJ G P
  have inc : ∀ v, S v → U v := fun _ h => live_mono (fun _ e => e.1) h
  have eq : restrictGraph R S = liveJ G (fun y => P y ∧ y ≠ x) := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    unfold restrictGraph liveJ inherited
    dsimp only [R, U]
    constructor
    · rintro ⟨⟨h, _, _⟩, sa, sb⟩
      exact ⟨h, sa, sb⟩
    · rintro ⟨h, sa, sb⟩
      exact ⟨⟨h, inc a sa, inc b sb⟩, sa, sb⟩
  have stay : ∀ v, S v → support R v →
      support (restrictGraph R S) v := by
    rw [eq]
    intro v hv _
    exact (support_iff_degree_pos (liveJ G (fun y => P y ∧ y ≠ x)) v).mpr
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) (live_degree h4 hv))
  have d : exc (liveJ G P) =
      exc (restrictGraph R S) + mass R S (complement S) + lost R S := by
    change exc R = _
    exact exact_drop R S stay
  rw [eq] at d
  have eight : MinEight R := fun v hv => by
    rw [support_liveJ_iff] at hv
    exact live_degree h4 hv
  have out : ¬ S x := by
    intro hs
    exact (live_subset hs).2 rfl
  obtain ⟨Q, w, sw, sx⟩ := hx
  have edge : Sub Q R := liveInside w sw
  by_cases meet : ∃ v, support Q v ∧ S v
  · have bound : 8 ≤ mass R S (complement S) := by
      refine Int.le_trans (cutEight_free h4 w S meet ⟨x, sx, out⟩) ?_
      apply total_le
      intro v
      by_cases sv : S v
      · simp only [keep, if_pos sv]
        exact Int.ofNat_le.mpr (gcount_mono (A := fun y => complement S y ∧ Q.Adj v y)
          (B := fun y => complement S y ∧ R.Adj v y)
          (fun y hy => ⟨hy.1, edge hy.2⟩))
      · simp [keep, sv]
    have loss := lost_nonneg eight S
    omega
  · have bound : 8 ≤ lost R S := by
      have hw := witness_eight h4 tests w
      have hlost := lost_subgraph eight edge S
        (fun v hv sv => meet ⟨v, hv, sv⟩)
      omega
    have nonneg : 0 ≤ mass R S (complement S) := by
      rw [← total_zero]
      apply total_le
      intro v
      unfold keep
      split <;> omega
    omega

/-- Parametric omitted-active-vertex gain, proved from local price tests via
the ported live-deletion energy argument (the arbitrary-order counterpart of
`LowerDensity.omittedGain` / `Master.proper_gain`). -/
theorem proper_gain_of_tests {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (tests : LocalTests G)
    (w : Witness G Q) (proper : order Q < supportSize G) :
    exc Q + 8 ≤ exc (J G) := by
  have ex : ∃ v : Fin n, active G v ∧ ¬ support Q v := by
    apply Classical.byContradiction
    intro no
    have le : supportSize G ≤ order Q := by
      rw [supportSize_eq_gcount_active, order_support_eq]
      apply gcount_mono
      intro v hv
      by_contra nv
      exact no ⟨v, hv, nv⟩
    omega
  obtain ⟨v, hv, off⟩ := ex
  have sub : Supported Q (fun y => y ≠ v) :=
    fun i hi => fun eq => off (eq ▸ hi)
  have hlive : live G (fun _ : Fin n => True) v := by
    rw [live_all]
    exact hv
  have gain := energy_erase h4 tests (fun _ : Fin n => True) hlive
  have contains := energy_contains h4 w sub
  have hJ := J_eq_liveJ_all G
  rw [hJ]
  have herase : (fun y : Fin n => (fun _ : Fin n => True) y ∧ y ≠ v) =
      (fun y : Fin n => y ≠ v) := by
    funext y; simp
  rw [herase] at gain
  omega

end LocalEnergy

/-- Parametric path-rank comparison bound from the path-rank certificate. -/
theorem pathRank {n : ℕ} {G : SimpleGraph (Fin n)} (cat : PathRankCatalogue n)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n)) :
    RankBound G 26 31 18 64 102 :=
  cat.rank h4 cap

/-- Parametric discharge of the comparison rank field of `Local n`. -/
theorem rank {n : ℕ} {G : SimpleGraph (Fin n)} (cat : PathRankCatalogue n)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n)) :
    RankBound G 26 31 18 64 102 :=
  pathRank cat h4 cap

/-- Parametric discharge of the large-order excess floor field of `Local n`,
derived from local price tests and parity. -/
theorem largeFloor {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (price : LocalPriceTests n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap n)) (w : Witness G Q)
    (big : 31 < order Q) : 18 ≤ exc Q := by
  have tests : LocalTests G := price h4 cap
  by_contra hnot
  have hle : exc Q ≤ 16 := by
    have even := even_exc Q
    omega
  have weak := weakPrice w (tests Q w)
  have hordInt : (order Q : ℤ) ≤ 32 := by
    have hprod : 760 * (order Q : ℤ) ≤ 1524 * 16 := by omega
    omega
  have hordNat : order Q ≤ 32 := by exact_mod_cast hordInt
  have h32 : order Q = 32 := by omega
  have strict := individual w (tests Q w) (by omega : order Q ≤ 37)
  omega

/-- Parametric discharge of the omitted-active-vertex gain field of `Local n`,
derived from local price tests via the live-deletion energy argument. -/
theorem omittedGain {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (price : LocalPriceTests n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap n)) (_fl : OrderFloor G 27)
    (w : Witness G Q) (proper : order Q < supportSize G) :
    exc Q + 8 ≤ exc (J G) :=
  proper_gain_of_tests h4 (price h4 cap) w proper

/-- Parametric discharge of the strict-transfer field of `Local n`, derived
from local price tests together with the proved omitted-gain and strictness
transfers. -/
theorem transfer {n : ℕ} {G : SimpleGraph (Fin n)}
    (price : LocalPriceTests n) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap n))
    (bad : ¬ Erdos151.General.Colourable G)
    (fl : OrderFloor G 27) (small : supportSize G ≤ 37) :
    (supportSize G : ℤ) < 2 * exc (J G) := by
  have tests : LocalTests G := price h4 cap
  have den : Strict G := strict small tests
  have gain : ProperGain G := fun Q w proper =>
    omittedGain price h4 cap fl w proper
  obtain ⟨Q, w⟩ := (Erdos151.GeneralLower.noncolourable_iff_witness).mp bad
  by_cases miss : ∃ x : Fin n, active G x ∧ ¬ support Q x
  · obtain ⟨x, hxact, hxnot⟩ := miss
    have hlt : order Q < supportSize G := by
      rw [order_support_eq, supportSize_eq_gcount_active]
      exact gcount_lt (S := support Q) (T := active G)
        (fun y hy => support_sub_active w hy) x hxact hxnot
    have hgain := gain Q w hlt
    have hden := den Q w
    have hloNat := fl Q w
    have hlo : (27 : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast hloNat
    have hsmall : (supportSize G : ℤ) ≤ 37 := by exact_mod_cast small
    omega
  · have hsub : ∀ x : Fin n, active G x → support Q x :=
      fun x hx => Classical.byContradiction fun nx => miss ⟨x, hx, nx⟩
    have hleNat : supportSize G ≤ order Q := by
      rw [supportSize_eq_gcount_active, order_support_eq]
      exact gcount_mono hsub
    have hle : (supportSize G : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast hleNat
    have hden := den Q w
    have he := exc_le h4 w
    omega

/-- Parametric room/order floor from the room certificate. -/
theorem roomFloor {n : ℕ} {G : SimpleGraph (Fin n)} (cat : RoomCatalogue n)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n))
    (hhi : highCountThreshold n - 7 ≤ graphHighCount G) :
    OrderFloor G 27 :=
  cat.floor h4 cap hhi

/-- Parametric discharge of the fixed-host order-floor field of `Local n`
from the residual finite room catalogue. -/
theorem fixedFloor {n : ℕ} {G : SimpleGraph (Fin n)} (cat : RoomCatalogue n)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap n))
    (hhi : highCountThreshold n - 7 ≤ graphHighCount G) :
    OrderFloor G 27 :=
  roomFloor cat h4 cap hhi

/-- Exact order-67 specialization of the parametric path-rank comparison bound. -/
theorem pathRank_at_67 {G : SimpleGraph (Fin 67)} (cat : PathRankCatalogue 67)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap 67)) :
    RankBound G 26 31 18 64 102 :=
  pathRank cat h4 cap

/-- Exact order-67 specialization of the discharged comparison rank field. -/
theorem rank_at_67 {G : SimpleGraph (Fin 67)} (cat : PathRankCatalogue 67)
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap 67)) :
    RankBound G 26 31 18 64 102 :=
  rank cat h4 cap

/-- Exact order-67 specialization of the discharged large-order excess floor. -/
theorem largeFloor_at_67 {G Q : SimpleGraph (Fin 67)}
    (price : LocalPriceTests 67) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap 67)) (w : Witness G Q)
    (big : 31 < order Q) : 18 ≤ exc Q :=
  largeFloor price h4 cap w big

/-- Exact order-67 specialization of the discharged omitted-vertex gain. -/
theorem omittedGain_at_67 {G Q : SimpleGraph (Fin 67)}
    (price : LocalPriceTests 67) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap 67)) (fl : OrderFloor G 27)
    (w : Witness G Q) (proper : order Q < supportSize G) :
    exc Q + 8 ≤ exc (J G) :=
  omittedGain price h4 cap fl w proper

/-- Exact order-67 specialization of the discharged strict-transfer field. -/
theorem transfer_at_67 {G : SimpleGraph (Fin 67)}
    (price : LocalPriceTests 67) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap 67))
    (bad : ¬ Erdos151.General.Colourable G)
    (fl : OrderFloor G 27) (small : supportSize G ≤ 37) :
    (supportSize G : ℤ) < 2 * exc (J G) :=
  transfer price h4 cap bad fl small

/-- Exact order-67 specialization of the parametric room/order floor. -/
theorem roomFloor_at_67 {G : SimpleGraph (Fin 67)}
    (cat : RoomCatalogue 67) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap 67))
    (hhi : highCountThreshold 67 - 7 ≤ graphHighCount G) :
    OrderFloor G 27 :=
  roomFloor cat h4 cap hhi

/-- Exact order-67 specialization of the discharged fixed-host order floor. -/
theorem fixedFloor_at_67 {G : SimpleGraph (Fin 67)}
    (cat : RoomCatalogue 67) (h4 : G.CliqueFree 4)
    (cap : graphCap G (degreeCap 67))
    (hhi : highCountThreshold 67 - 7 ≤ graphHighCount G) :
    OrderFloor G 27 :=
  fixedFloor cat h4 cap hhi

/-- Parametric path-rank inequality discharged from a graph-level path-rank
contact datum. -/
theorem pathRankInequality {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (contact : PathRankContact n G) (w : Witness G Q)
    (lo : 26 ≤ order Q) (hi : order Q ≤ 31) (he : exc Q ≤ 18) :
    64 * (order Q : ℤ) ≤ 102 * exc Q :=
  contact.rank Q w lo hi he

/-- Exact order-67 specialization of the contact-derived path-rank
inequality. -/
theorem pathRankInequality_at_67 {G Q : SimpleGraph (Fin 67)}
    (contact : PathRankContact 67 G) (w : Witness G Q)
    (lo : 26 ≤ order Q) (hi : order Q ≤ 31) (he : exc Q ≤ 18) :
    64 * (order Q : ℤ) ≤ 102 * exc Q :=
  contact.rank Q w lo hi he

/-- Parametric room-floor inequality discharged from room contact data. -/
theorem roomFloorInequality {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (contact : RoomContact n G) (w : Witness G Q) :
    27 ≤ order Q :=
  contact.floor Q w

/-- Exact order-67 specialization of the room-floor inequality. -/
theorem roomFloorInequality_at_67 {G Q : SimpleGraph (Fin 67)}
    (contact : RoomContact 67 G) (w : Witness G Q) :
    27 ≤ order Q :=
  contact.floor Q w

/-- The room score contact contradiction yields an order floor directly. -/
theorem roomFloor_of_contact {n : ℕ} {G : SimpleGraph (Fin n)}
    (data : RoomFloorContact n G) : OrderFloor G 27 :=
  RoomFloorContact.floor data

/- ## Graph-level order-67 contact and certificate construction

The two catalogue interfaces are already graph-level derived certificates:
`PathRankCatalogue` and `RoomCatalogue` store graph-indexed contact families
rather than conditional scalar inputs.  At order 67, both graph contact
families (and hence both catalogues, and a full `Local 67`) are constructed
from an order-67 `Master.Local` catalogue under `H 67 = 14`, using the
order-67 `Master.Local.rank` and `Master.room26`/`Exterior41.order27`
arguments after transporting across the `SimpleGraph`/`Reduction.Graph`
presentation boundary. -/

/-- Predicate cardinality agrees between the general layer and the order-67
reduction counting interface. -/
lemma gcount_eq_reduction_count_67 {n : ℕ} (A : Fin n → Prop) :
    gcount A = Erdos151.Order67.Reduction.count A := by
  simpa [gcount, graphSupport, Erdos151.Order67.Adapters.collect]
    using Erdos151.Order67.Adapters.card_collect A

lemma exterior_total_eq_finset_67 (f : Fin 67 → ℤ) :
    Erdos151.Order67.Exterior41.total f = ∑ v : Fin 67, f v := by
  have h := List.sum_toFinset f (l := List.finRange 67)
    (List.nodup_finRange 67)
  have hto : (List.finRange 67).toFinset = Finset.univ := by
    ext x; simp
  calc
    Erdos151.Order67.Exterior41.total f = ((List.finRange 67).map f).sum := rfl
    _ = (List.finRange 67).toFinset.sum f := h
    _ = Finset.univ.sum f := by rw [hto]

/-- The witness order transports to the order-67 `Exterior41.order`. -/
lemma order_eq_exterior_order_67 (Q : SimpleGraph (Fin 67)) :
    order Q = Erdos151.Order67.Exterior41.order (toOrderGraph Q) := by
  unfold order Erdos151.Order67.Exterior41.order
  exact gcount_eq_reduction_count_67
    (fun v : Fin 67 => ∃ y : Fin 67, Q.Adj v y)

/-- Ambient graph degree agrees with the order-67 `Reduction.degree`. -/
lemma graphDegree_eq_reduction_degree_67 (Q : SimpleGraph (Fin 67))
    (v : Fin 67) :
    graphDegree Q v =
      Erdos151.Order67.Reduction.degree (toOrderGraph Q) v := by
  unfold graphDegree Erdos151.Order67.Reduction.degree
  exact (gcount_eq_reduction_count_67
    (fun u : Fin 67 => Q.Adj v u)).symm

/-- Twice the edge count agrees with the order-67 `Exterior41.twice`. -/
lemma twice_eq_exterior_twice_67 (Q : SimpleGraph (Fin 67)) :
    twice Q = Erdos151.Order67.Exterior41.twice (toOrderGraph Q) := by
  rw [← Erdos151.Order67.Exterior41.sum_degree (toOrderGraph Q)]
  unfold twice
  rw [exterior_total_eq_finset_67]
  apply Finset.sum_congr rfl
  intro v _
  rw [graphDegree_eq_reduction_degree_67 Q v]

/-- Excess transports to the order-67 `Lower33.exc`. -/
lemma exc_eq_lower33_exc_67 (Q : SimpleGraph (Fin 67)) :
    exc Q = Erdos151.Order67.Lower33.exc (toOrderGraph Q) := by
  unfold exc Erdos151.Order67.Lower33.exc
  rw [twice_eq_exterior_twice_67, order_eq_exterior_order_67]

/-- General witnesses transport to order-67 reduction witnesses. -/
lemma witness_to_reduction_67 {G Q : SimpleGraph (Fin 67)}
    (w : Witness G Q) :
    Erdos151.Order67.Reduction.Witness (toOrderGraph G) (toOrderGraph Q) :=
  orderWitness_of_witness w

/-- Safe predicates agree on the order-67 graph presentation. -/
lemma graphSafe_iff_reductionSafe_67 (G : SimpleGraph (Fin 67))
    (A : Fin 67 → Prop) :
    graphSafe G A ↔
      Erdos151.Order67.Reduction.Safe
        (Erdos151.Order67.Adapters.ofSimple G) A := by
  constructor
  · rintro ⟨htri, hbare⟩
    constructor
    · intro x hx y hy z hz h
      exact htri x hx y hy z hz h
    · intro x hx y hy h
      exact hbare x hx y hy h
  · rintro ⟨htri, hbare⟩
    constructor
    · intro x hx y hy z hz h
      exact htri x hx y hy z hz h
    · intro x hx y hy h
      exact hbare x hx y hy h

lemma cap13_to_reduction_cap_67 (G : SimpleGraph (Fin 67))
    (cap : graphCap G 13) :
    Erdos151.Order67.Reduction.Cap (toOrderGraph G) := by
  intro S hS
  have hS' : Erdos151.Order67.Reduction.Safe
      (Erdos151.Order67.Adapters.ofSimple G) S := by
    exact hS
  have hc : gcount S ≤ 13 :=
    cap S ((graphSafe_iff_reductionSafe_67 G S).mpr hS')
  rw [gcount_eq_reduction_count_67 S] at hc
  exact hc

lemma k4free_to_reduction_67 (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4) :
    Erdos151.Order67.Reduction.K4Free (toOrderGraph G) :=
  (Erdos151.Order67.Adapters.k4free_iff (G := G)).mpr h4

lemma graphBareDegree_eq_reduction_67 (G : SimpleGraph (Fin 67))
    (v : Fin 67) :
    graphBareDegree G v =
      Erdos151.Order67.Reduction.bareDegree (toOrderGraph G) v := by
  unfold graphBareDegree Erdos151.Order67.Reduction.bareDegree
  exact (gcount_eq_reduction_count_67
    (fun u : Fin 67 => graphBare G v u)).symm

lemma graphHighCount_eq_reduction_67 {G : SimpleGraph (Fin 67)}
    (hH : Erdos151.H 67 = 14) :
    graphHighCount G =
      Erdos151.Order67.Reduction.highCount (toOrderGraph G) := by
  unfold graphHighCount Erdos151.Order67.Reduction.highCount
  rw [← gcount_eq_reduction_count_67
    (fun v : Fin 67 =>
      6 ≤ Erdos151.Order67.Reduction.bareDegree (toOrderGraph G) v)]
  apply gcount_congr
  intro v
  rw [← graphBareDegree_eq_reduction_67 G v]
  unfold graphHigh highDegreeThreshold
  rw [hH]

lemma highCountThreshold_at_67 (hH : Erdos151.H 67 = 14) :
    highCountThreshold 67 = 33 := by
  unfold highCountThreshold safeSetCap
  rw [hH]

set_option maxRecDepth 10000 in
/-- Graph-level path-rank contact datum at order 67, constructed from an
order-67 `Master.Local` catalogue and `H 67 = 14`. -/
noncomputable def pathRankContact_at_67 (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap 67)) :
    PathRankContact 67 G :=
  PathRankContact.ofRank (G := G) h4 cap (by
    intro Q w lo hi he
    have hC : degreeCap 67 = 13 := by
      unfold degreeCap safeSetCap
      omega
    have cap13 : graphCap G 13 := by
      rw [← hC]
      exact cap
    have k := k4free_to_reduction_67 G h4
    have c := cap13_to_reduction_cap_67 G cap13
    have rk := Erdos151.Order67.Master.Local.rank a k c
    have w' := witness_to_reduction_67 w
    have h := rk (toOrderGraph Q) w' lo hi he
    rwa [← order_eq_exterior_order_67 Q, ← exc_eq_lower33_exc_67 Q] at h)

set_option maxRecDepth 10000 in
/-- Graph-level room contact datum at order 67, constructed from an order-67
`Master.Local` catalogue under `H 67 = 14`. -/
noncomputable def roomContact_at_67 (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap 67))
    (hhi : highCountThreshold 67 - 7 ≤ graphHighCount G) :
    RoomContact 67 G :=
  RoomContact.ofFloor (G := G) h4 (by
    intro Q w
    have hC : degreeCap 67 = 13 := by
      unfold degreeCap safeSetCap
      omega
    have cap13 : graphCap G 13 := by
      rw [← hC]
      exact cap
    have k := k4free_to_reduction_67 G h4
    have c := cap13_to_reduction_cap_67 G cap13
    have hth := highCountThreshold_at_67 hH
    have h26 : 26 ≤ Erdos151.Order67.Reduction.highCount (toOrderGraph G) := by
      rw [← graphHighCount_eq_reduction_67 hH]
      omega
    have data := Erdos151.Order67.Review.data a.early k c
    have room := Erdos151.Order67.Master.room26 k c h26 data
    have w' := witness_to_reduction_67 w
    have h := Erdos151.Order67.Exterior41.order27 k c room data w'
    rw [order_eq_exterior_order_67 Q]
    exact h)

/-- The order-67 path-rank catalogue is constructed unconditionally from an
order-67 `Master.Local` catalogue and `H 67 = 14`. -/
noncomputable def pathRankCatalogue_at_67 (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) : PathRankCatalogue 67 :=
  PathRankCatalogue.ofGraphContacts fun {G} h4 cap =>
    pathRankContact_at_67 hH a h4 cap

/-- The order-67 room catalogue is constructed unconditionally from an
order-67 `Master.Local` catalogue and `H 67 = 14`. -/
noncomputable def roomCatalogue_at_67 (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) : RoomCatalogue 67 :=
  RoomCatalogue.ofGraphContacts fun {G} h4 cap hhi =>
    roomContact_at_67 hH a h4 cap hhi

/-- A complete structured order-67 local hypothesis whose two catalogues are
derived from graph-level contact data constructed from `Master.Local`. -/
noncomputable def local_at_67_ofMaster (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) (price : LocalPriceTests 67) :
    Local 67 :=
  Local.ofGraphContacts
    (fun {G} h4 cap => pathRankContact_at_67 hH a h4 cap)
    (fun {G} h4 cap hhi => roomContact_at_67 hH a h4 cap hhi)
    price
    (fun _ => a)

/-- The derived path-rank certificate of `local_at_67_ofMaster` is the
graph-level constructed path-rank catalogue. -/
theorem local_at_67_ofMaster_pathCertificate
    (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) (price : LocalPriceTests 67) :
    (local_at_67_ofMaster hH a price).pathCertificate =
      pathRankCatalogue_at_67 hH a :=
  rfl

/-- The derived room certificate of `local_at_67_ofMaster` is the graph-level
constructed room catalogue. -/
theorem local_at_67_ofMaster_roomCertificate
    (hH : Erdos151.H 67 = 14)
    (a : Erdos151.Order67.Master.Local) (price : LocalPriceTests 67) :
    (local_at_67_ofMaster hH a price).roomCertificate =
      roomCatalogue_at_67 hH a :=
  rfl

/-- Assemble the full generalized local-density obligational record from a
structured `Local n`, discharging all five former fields through the
parametric theorems `rank`, `largeFloor`, `omittedGain`, `transfer`, and
`fixedFloor`. -/
@[irreducible] def Local.toDensity {n : ℕ} (a : Local n) :
    GeneralLower.Local (GeneralLower.defaultParams n) where
  supportFloor_le_orderFloor := Nat.le_refl 27
  rank := Erdos151.GeneralLocal.rank a.pathCertificate
  pathFloor := by
    intro G h4 cap fl rank Q w small
    exact Erdos151.GeneralLocal.pathFloor fl rank w small
  largeFloor := by
    intro G h4 cap Q w big
    exact Erdos151.GeneralLocal.largeFloor a.prices h4 cap w big
  omittedGain := by
    intro G h4 cap fl Q w proper
    exact Erdos151.GeneralLocal.omittedGain a.prices h4 cap fl w proper
  transfer := by
    intro G h4 cap bad fl small
    exact Erdos151.GeneralLocal.transfer a.prices h4 cap bad fl small
  skipMiddle := by
    intro G h4 cap bad rank e spanAll
    exact Erdos151.GeneralLocal.skipMiddle h4 rank e spanAll bad
  fixedFloor := by
    intro G h4 cap hhi
    exact Erdos151.GeneralLocal.fixedFloor a.roomCertificate h4 cap hhi

/-- Generalized local-density and comparison obligations of a structured
local hypothesis, exposed as `Local.density`. -/
theorem Local.density {n : ℕ} (a : Local n) :
    GeneralLower.Local (GeneralLower.defaultParams n) :=
  a.toDensity

@[simp] theorem Local.density_eq_toDensity {n : ℕ} (a : Local n) :
    a.density = a.toDensity :=
  rfl

/-- Project the generalized local-density obligations from a structured local
hypothesis. -/
theorem Local.toObligations {n : ℕ} (a : Local n) : Obligations n :=
  a.density

/-- The order-67 specialization of the generalized local obligations. -/
theorem Local.toObligations_at_67 {a : Local 67} :
    a.toObligations = a.density :=
  rfl

/-- Project a structured order-67 local hypothesis to the order-67 master
catalogue. -/
def toMasterLocal (a : Local 67) : Erdos151.Order67.Master.Local :=
  a.order67Local rfl

/-- Construct a structured order-67 local hypothesis from an order-67 master
catalogue, an explicit package of generalized local obligations, and the
residual local price-test input. -/
noncomputable def ofMasterLocal (a : Erdos151.Order67.Master.Local)
    (density : GeneralLower.Local Erdos151.GeneralLower.factsParams67)
    (price : LocalPriceTests 67) :
    Local 67 where
  pathContact := fun {G} h4 cap =>
    PathRankContact.ofRank (G := G) h4 cap
      (fun Q w lo hi he => density.rank h4 cap Q w lo hi he)
  roomContact := fun {G} h4 cap hhi =>
    RoomContact.ofFloor (G := G) h4
      (fun Q w => density.fixedFloor h4 cap hhi Q w)
  prices := price
  order67Local := fun _ => a

/-- Projecting after reconstructing recovers the order-67 master catalogue. -/
theorem toMasterLocal_ofMasterLocal (a : Erdos151.Order67.Master.Local)
    (density : GeneralLower.Local Erdos151.GeneralLower.factsParams67)
    (price : LocalPriceTests 67) :
    toMasterLocal (ofMasterLocal a density price) = a :=
  rfl

/-- Reconstructing from the projections recovers the structured order-67 local
hypothesis. -/
theorem ofMasterLocal_toMasterLocal (a : Local 67) :
    ofMasterLocal (toMasterLocal a) a.toDensity a.prices = a := by
  cases a with
  | mk pathContact roomContact prices order67Local =>
    simp only [ofMasterLocal, toMasterLocal]

/-- Exact order-67 specialization of the generalized local obligations to the
order-67 parameter tuple. -/
theorem obligations_at_67 :
    Obligations 67 = GeneralLower.Local Erdos151.GeneralLower.factsParams67 :=
  rfl

/-- Parametric `skipDirect` (`LowerDensity.skipDirect`). -/
theorem skipDirect {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102) (gain : ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G)
    (e : exc (J G) ≤ 18) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G := by
  by_cases small : supportSize G ≤ 31
  · have low : Individual14 G := by
      intro Q w
      have smallQ : order Q ≤ 31 :=
        Nat.le_trans (Witness.order_le_supportSize w) small
      have hpath := pathFloor fl rank w smallQ
      omega
    have spanAll := span fl gain low (by omega : exc (J G) ≤ 20)
    exact skipMiddle h4 rank (by omega) spanAll bad
  · omega

/-- Parametric strictness transfer (`LowerDensity.transfer`) from explicit
omitted-gain and strict-density premises. -/
theorem transfer_of_gain {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (bad : ¬ Erdos151.General.Colourable G)
    (fl : OrderFloor G 27) (small : supportSize G ≤ 37)
    (gain : ProperGain G) (den : Strict G) :
    (supportSize G : ℤ) < 2 * exc (J G) := by
  obtain ⟨Q, w⟩ := (Erdos151.GeneralLower.noncolourable_iff_witness).mp bad
  by_cases miss : ∃ x : Fin n, active G x ∧ ¬ support Q x
  · obtain ⟨x, hxact, hxnot⟩ := miss
    have hlt : order Q < supportSize G := by
      rw [order_support_eq, supportSize_eq_gcount_active]
      exact gcount_lt (S := support Q) (T := active G)
        (fun y hy => support_sub_active w hy) x hxact hxnot
    have hgain := gain Q w hlt
    have hden := den Q w
    have hloNat := fl Q w
    have hlo : (27 : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast hloNat
    have hsmall : (supportSize G : ℤ) ≤ 37 := by exact_mod_cast small
    omega
  · have hsub : ∀ x : Fin n, active G x → support Q x :=
      fun x hx => Classical.byContradiction fun nx => miss ⟨x, hx, nx⟩
    have hleNat : supportSize G ≤ order Q := by
      rw [supportSize_eq_gcount_active, order_support_eq]
      exact gcount_mono hsub
    have hle : (supportSize G : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast hleNat
    have hden := den Q w
    have he := exc_le h4 w
    omega

/-- Parametric small-excess span and deletion package (`LowerDensity.smallExcess`). -/
theorem smallExcess {n : ℕ} {G : SimpleGraph (Fin n)}
    (fl : OrderFloor G 27) (small : supportSize G ≤ 37)
    (tests : LocalTests G) (gain : ProperGain G)
    (e : exc (J G) ≤ 20) :
    (∀ Q : SimpleGraph (Fin n), Witness G Q → order Q = supportSize G) ∧
      (∀ x : Fin n, active G x →
        GraphColourable (inherited G (fun y => y ≠ x))) := by
  have low : Individual14 G :=
    individual14 fl (strict small tests)
  exact ⟨fun Q w => span fl gain low e Q w,
    fun x hx => deleteActive fl gain low e hx⟩

/-- Degree monotonicity for `twice`. -/
theorem twice_mono {n : ℕ} {Q H : SimpleGraph (Fin n)} (s : Sub Q H) :
    twice Q ≤ twice H := by
  unfold twice
  apply Finset.sum_le_sum
  intro v _
  exact_mod_cast graphDegree_mono s v

/-- Parametric live-gain transfer (`LowerDensity.liveGain`). -/
theorem liveGain {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (Y : Fin n → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (w : Witness G Q) (s : Supported Q Y)
    (omits : ∃ x : Fin n, live G Y x ∧ ¬ support Q x) :
    exc Q + 8 ≤ exc (liveJ G Y) := by
  obtain ⟨x, hxLive, hxNot⟩ := omits
  obtain ⟨R, wr, sr, hxR⟩ := hxLive
  have hroom : gcount (live G Y) < order Q + order R := by
    have hQ : 24 ≤ order Q := fl Q w
    have hR : 24 ≤ order R := fl R wr
    omega
  have hfloor : ∀ v : Fin n, live G Y v →
      8 ≤ graphDegree (inherited G (live G Y)) v :=
    fun v hv => live_degree h4 hv
  exact crossingGain (G := G) (Q := Q) (R := R) h4 wr
    (S := live G Y) (liveInside w s) (liveInside wr sr) hfloor hroom
    ⟨x, hxR, hxNot⟩

/-- Parametric live-span transfer (`LowerDensity.liveSpan`). -/
theorem liveSpan {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (Y : Fin n → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (low : Individual14 G) (e : exc (liveJ G Y) ≤ 20)
    (w : Witness G Q) (s : Supported Q Y) :
    support Q = live G Y := by
  funext v
  apply propext
  constructor
  · intro hv
    exact supported_live w s v hv
  · intro hv
    by_contra nv
    have hgain := liveGain h4 Y fl small w s ⟨v, hv, nv⟩
    have hl := low Q w
    omega

/-- Parametric live-deletion transfer (`LowerDensity.deleteLive`). -/
theorem deleteLive {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (Y : Fin n → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (low : Individual14 G) (e : exc (liveJ G Y) ≤ 20)
    {x : Fin n} (hx : live G Y x) :
    GraphColourable (inherited G (fun v => Y v ∧ v ≠ x)) := by
  apply (terminal_iff_hit Y (fun y => y = x)).mpr
  intro Q w s
  refine ⟨x, ?_, rfl⟩
  have hs := liveSpan h4 Y fl small low e w s
  rw [hs]
  exact hx

/-- Parametric live alternatives (`LowerDensity.liveAlternatives`). -/
theorem liveAlternatives {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (Y : Fin n → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (w : Witness G Q) (s : Supported Q Y) :
    ((gcount (live G Y) ≤ order Q) ∧ exc Q ≤ exc (liveJ G Y)) ∨
      (24 ≤ order Q ∧ exc Q + 8 ≤ exc (liveJ G Y)) := by
  by_cases omits : ∃ x : Fin n, live G Y x ∧ ¬ support Q x
  · right
    exact ⟨fl Q w, liveGain h4 Y fl small w s omits⟩
  · left
    have hle : gcount (live G Y) ≤ order Q := by
      rw [order_support_eq]
      apply gcount_mono
      intro x hx
      by_contra nx
      exact omits ⟨x, hx, nx⟩
    refine ⟨hle, ?_⟩
    have hleInt : (gcount (live G Y) : ℤ) ≤ (order Q : ℤ) := by
      exact_mod_cast hle
    have hedge := twice_mono (liveInside w s)
    have hord := liveOrder (G := G) (Y := Y)
    unfold exc
    rw [hord]
    omega

/-- Parametric live strictness transfer (`LowerDensity.liveTransfer`). -/
theorem liveTransfer {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (Y : Fin n → Prop)
    (fl : OrderFloor G 24)
    (small : gcount (live G Y) ≤ 37) (den : Strict G)
    (bad : ¬ GraphColourable (inherited G Y)) :
    (gcount (live G Y) : ℤ) < 2 * exc (liveJ G Y) := by
  obtain ⟨Q, w, s⟩ := (noncolourable_inherited_iff).mp bad
  have hden := den Q w
  have hsmall : (gcount (live G Y) : ℤ) ≤ 37 := by exact_mod_cast small
  rcases liveAlternatives (G := G) (Q := Q) h4 Y fl small w s with
    ⟨u, v⟩ | ⟨u, v⟩
  · have u' : (gcount (live G Y) : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast u
    omega
  · have u' : (24 : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast u
    omega

/-- Parametric live weak-price transfer (`LowerDensity.liveWeak`). -/
theorem liveWeak {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (Y : Fin n → Prop)
    (fl : OrderFloor G 24)
    (small : gcount (live G Y) ≤ 37) (den : WeakPrice G)
    (bad : ¬ GraphColourable (inherited G Y)) :
    760 * (gcount (live G Y) : ℤ) ≤ 1524 * exc (liveJ G Y) := by
  obtain ⟨Q, w, s⟩ := (noncolourable_inherited_iff).mp bad
  have hden := den Q w
  have hsmall : (gcount (live G Y) : ℤ) ≤ 37 := by exact_mod_cast small
  rcases liveAlternatives (G := G) (Q := Q) h4 Y fl small w s with
    ⟨u, v⟩ | ⟨u, v⟩
  · have u' : (gcount (live G Y) : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast u
    omega
  · have u' : (24 : ℤ) ≤ (order Q : ℤ) := by exact_mod_cast u
    omega

/- ### Arrows, rings, shading, and feeds -/

/-- A symmetric successor-with-ban orientation of graph edges, mirroring
`LowerDensity.Arrows`. -/
structure Arrows {n : ℕ} (Q : SimpleGraph (Fin n)) where
  f : Fin n → Fin n → Fin n
  symm : ∀ x y, f x y = f y x
  step : ∀ x y, Q.Adj x y → Q.Adj x (f x y)
  ban : ∀ s : Fin n → Fin n → Option Bool,
    (∀ x y, s x y = s y x) →
    (∀ ⦃x y b⦄, s x y = some b → Q.Adj x y) →
    (∃ x y b, s x y = some b) →
    (∀ x y b, s x y = some b →
      s x (f x y) = some (!b) ∨ s y (f x y) = some (!b)) →
    False

namespace Arrows

variable {n : ℕ} {Q : SimpleGraph (Fin n)}

theorem turn (a : Arrows Q) {x y : Fin n} (e : Q.Adj x y) :
    Q.Adj y (a.f x y) := by
  rw [a.symm x y]
  exact a.step y x (Q.adj_symm e)

theorem banStar (a : Arrows Q) (x : Fin n) (c : Fin n → Option Bool)
    (adj : ∀ u b, c u = some b → Q.Adj x u)
    (nonempty : ∃ u b, c u = some b)
    (opp : ∀ u b, c u = some b → c (a.f x u) = some (!b)) : False := by
  let s : Fin n → Fin n → Option Bool :=
    fun i j => if i = x then c j else if j = x then c i else none
  have sym : ∀ i j, s i j = s j i := by
    intro i j
    by_cases h : i = x <;> by_cases g : j = x <;> simp [s, h, g]
  have edge (i j b) (h : s i j = some b) :
      i = x ∧ c j = some b ∨ j = x ∧ c i = some b := by
    by_cases hi : i = x
    · exact .inl ⟨hi, by simpa [s, hi] using h⟩
    by_cases hj : j = x
    · exact .inr ⟨hj, by simpa [s, hi, hj] using h⟩
    simp [s, hi, hj] at h
  obtain ⟨u, b, e⟩ := nonempty
  refine a.ban s sym ?_ ⟨x, u, b, by simp [s, e]⟩ ?_
  · intro i j d h
    rcases edge i j d h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact adj _ _ h'
    · exact Q.adj_symm (adj _ _ h')
  · intro i j d h
    rcases edge i j d h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact .inl (by simp [s, opp _ _ h'])
    · rw [a.symm]
      exact .inr (by simp [s, opp _ _ h'])

private theorem ne_adj {x y : Fin n} (e : Q.Adj x y) : x ≠ y :=
  fun h => Q.irrefl (h ▸ e)

/-- A four-step successor cycle is impossible. -/
theorem four_ne (a : Arrows Q) {x y : Fin n} (e : Q.Adj x y) :
    a.f x (a.f x (a.f x (a.f x y))) ≠ y := by
  let v := a.f x y
  let w := a.f x v
  let z := a.f x w
  intro cycle
  change a.f x z = y at cycle
  have ev : Q.Adj x v := a.step x y e
  have ew : Q.Adj x w := a.step x v ev
  have ez : Q.Adj x z := a.step x w ew
  have vy : v ≠ y := Ne.symm (ne_adj (a.turn e))
  have vw : v ≠ w := ne_adj (a.turn ev)
  have zy : z ≠ y := cycle ▸ ne_adj (a.turn ez)
  have zw : z ≠ w := Ne.symm (ne_adj (a.turn ew))
  let c (u : Fin n) : Option Bool :=
    if u = y ∨ u = w then some true else
    if u = v ∨ u = z then some false else none
  have cy : c y = some true := by simp [c]
  have cw : c w = some true := by simp [c]
  have cv : c v = some false := by simp [c, vy, vw]
  have cz : c z = some false := by simp [c, zy, zw]
  have cases' (u : Fin n) (b : Bool) (h : c u = some b) :
      u = y ∨ u = v ∨ u = w ∨ u = z := by
    unfold c at h
    split at h
    · rename_i t
      exact t.elim .inl (fun s => .inr (.inr (.inl s)))
    · split at h
      · rename_i t
        exact t.elim (fun s => .inr (.inl s)) (fun s => .inr (.inr (.inr s)))
      · contradiction
  apply a.banStar x c _ ⟨y, true, cy⟩
  · intro u b h
    rcases cases' u b h with rfl | rfl | rfl | rfl
    · rw [cy] at h
      cases h
      exact cv
    · rw [cv] at h
      cases h
      exact cw
    · rw [cw] at h
      cases h
      exact cz
    · rw [cz] at h
      cases h
      exact cycle.symm ▸ cy
  · intro u b h
    rcases cases' u b h with rfl | rfl | rfl | rfl <;> assumption

theorem next_ne (a : Arrows Q) {x y : Fin n} (e : Q.Adj x y) :
    a.f x (a.f x y) ≠ y := by
  intro eq
  exact a.four_ne e ((congrArg (fun u => a.f x (a.f x u)) eq).trans eq)

theorem three_ne (a : Arrows Q) (k : Q.CliqueFree 4) {x y : Fin n} (e : Q.Adj x y) :
    a.f x (a.f x (a.f x y)) ≠ y := by
  intro eq
  have p := a.step x y e
  have q := a.step x (a.f x y) p
  exact graphCliqueFour_false k e p q (a.turn e) (a.turn p)
    (by have h := a.turn q; rw [eq] at h; exact h)

end Arrows

/-- A closed ring of positions from `x` under an arrow orientation. -/
structure Ring {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q) (x : Fin n)
    (S : Fin n → Prop) : Prop where
  sub : ∀ u, S u → Q.Adj x u
  step : ∀ u, S u → S (a.f x u)
  prev : ∀ u, S u → ∃ v, S v ∧ a.f x v = u
  minimal : ∀ T : Fin n → Prop, (∀ v, T v → S v) → (∃ v, T v) →
    (∀ v, T v → T (a.f x v)) → ∀ v, S v → T v
  size : 5 ≤ gcount S

namespace Arrows

/-- Five consecutive positions on a closed ring are distinct. -/
theorem closed_size {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q)
    (k : Q.CliqueFree 4) {x : Fin n} {S : Fin n → Prop}
    (sub : ∀ u, S u → Q.Adj x u) (inh : ∃ v, S v)
    (step : ∀ u, S u → S (a.f x u)) : 5 ≤ gcount S := by
  obtain ⟨u, hu⟩ := inh
  let v := a.f x u
  let w := a.f x v
  let y := a.f x w
  let z := a.f x y
  have hv : S v := step _ hu
  have hw : S w := step _ hv
  have hy : S y := step _ hw
  have hz : S z := step _ hy
  have uv : u ≠ v := ne_adj (a.turn (sub _ hu))
  have vw : v ≠ w := ne_adj (a.turn (sub _ hv))
  have wy : w ≠ y := ne_adj (a.turn (sub _ hw))
  have yz : y ≠ z := ne_adj (a.turn (sub _ hy))
  have uw : u ≠ w := Ne.symm (a.next_ne (sub _ hu))
  have vy : v ≠ y := Ne.symm (a.next_ne (sub _ hv))
  have wz : w ≠ z := Ne.symm (a.next_ne (sub _ hw))
  have uy : u ≠ y := Ne.symm (a.three_ne k (sub _ hu))
  have vz : v ≠ z := Ne.symm (a.three_ne k (sub _ hv))
  have uz : u ≠ z := Ne.symm (a.four_ne (sub _ hu))
  have nd : [u, v, w, y, z].Nodup := by simp [uv, vw, wy, yz, uw, vy, wz, uy, vz, uz]
  have inside : [u, v, w, y, z] ⊆
      (List.finRange n).filter (fun t => decide (S t)) := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rw [List.mem_filter]
    constructor
    · exact List.mem_finRange t
    · rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [hu, hv, hw, hy, hz]
  have hle : 5 ≤ ((List.finRange n).filter (fun t => decide (S t))).length :=
    nd.length_le_of_subset inside
  rw [← gcount_eq_filter_length (S := S)] at hle
  exact hle

end Arrows

private theorem minimise {α : Type} (f : α → ℕ) (P : α → Prop) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ c, P c → ¬ f c < f b := by
  suffices ∀ k, ∀ b, P b → f b = k → ∃ d, P d ∧ ∀ c, P c → ¬ f c < f d from
    this _ a ha rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b hb e
    by_cases better : ∃ c, P c ∧ f c < f b
    · obtain ⟨c, hc, lt⟩ := better
      exact ih (f c) (e ▸ lt) c hc rfl
    · exact ⟨b, hb, fun c hc lt => better ⟨c, hc, lt⟩⟩

/-- Every supported vertex has a closed ring (`LowerDensity.ring`). -/
theorem ring {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q)
    (k : Q.CliqueFree 4) (x : Fin n) (hx : support Q x) :
    ∃ S : Fin n → Prop, Ring a x S := by
  let P (T : Fin n → Prop) :=
    (∀ u, T u → Q.Adj x u) ∧ (∃ u, T u) ∧ (∀ u, T u → T (a.f x u))
  obtain ⟨S, ⟨sub, ⟨u, hu⟩, step⟩, least⟩ :=
    minimise (fun T : Fin n → Prop => gcount T) P (fun u => Q.Adj x u)
      ⟨fun _ h => h, hx, a.step x⟩
  have minimal (T : Fin n → Prop) (inc : ∀ v, T v → S v) (ex : ∃ v, T v)
      (cl : ∀ v, T v → T (a.f x v)) (v : Fin n) (h : S v) : T v :=
    Classical.byContradiction fun no => least T ⟨fun i hi => sub i (inc i hi), ex, cl⟩
      (gcount_lt (S := T) (T := S) inc v h no)
  refine ⟨S, sub, step, ?_, minimal, a.closed_size k sub ⟨u, hu⟩ step⟩
  apply minimal (fun t => ∃ v, S v ∧ a.f x v = t)
  · rintro _ ⟨v, hv, rfl⟩
    exact step _ hv
  · exact ⟨_, u, hu, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, step _ hv, rfl⟩

/- ### Feeders -/

/-- A feeder first hits the ring `S` at `y`. -/
inductive Feeds {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q) (x : Fin n)
    (S : Fin n → Prop) (y : Fin n) : Fin n → Prop
  | last {z : Fin n} : Q.Adj x z → ¬ S z → a.f x z = y → Feeds a x S y z
  | more {z : Fin n} : Q.Adj x z → ¬ S z →
      Feeds a x S y (a.f x z) → Feeds a x S y z

/-- A paid ring position has at least four feeders. -/
def Paid {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q) (x : Fin n)
    (S : Fin n → Prop) (y : Fin n) : Prop :=
  S y ∧ 4 ≤ gcount (Feeds a x S y)

/- ### Shading -/

/-- Shade a spoke from the first hit `y` along a ring. -/
inductive Shade {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q) (x y : Fin n)
    (B : Fin n → Prop) : Fin n → Bool → Prop
  | last {z : Fin n} : Q.Adj x z → z ≠ y → a.f x z = y → B z →
      Shade a x y B z true
  | prev {z : Fin n} {b : Bool} : Q.Adj x z → z ≠ y →
      Shade a x y B (a.f x z) b → Shade a x y B z (!b)

namespace Shade

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q} {x y z : Fin n}
  {B : Fin n → Prop} {b : Bool}

theorem pos (h : Shade a x y B z b) : Q.Adj x z ∧ z ≠ y := by
  cases h <;> constructor <;> assumption

theorem unique {c : Bool} (h : Shade a x y B z b) (g : Shade a x y B z c) :
    b = c := by
  induction h generalizing c with
  | last _ _ eq _ =>
    cases g with
    | last => rfl
    | prev _ _ u => exact (u.pos.2 eq).elim
  | prev _ _ u ih =>
    cases g with
    | last _ _ eq _ => exact (u.pos.2 eq).elim
    | prev _ _ v => exact congrArg Bool.not (ih v)

theorem rule (h : Shade a x y B z b) :
    Shade a x y B (a.f x z) (!b) ∨ (a.f x z = y ∧ B z ∧ b = true) := by
  cases h with
  | last _ _ e p => exact .inr ⟨e, p, rfl⟩
  | prev _ _ h => exact .inl (by simpa using h)

theorem mono {C : Fin n → Prop} (h : Shade a x y B z b)
    (sub : ∀ u, B u → C u) : Shade a x y C z b := by
  induction h with
  | last e neq f m => exact .last e neq f (sub _ m)
  | prev e neq _ ih => exact .prev e neq ih

end Shade

noncomputable def paint {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q)
    (x y : Fin n) (B : Fin n → Prop) (root : Option Bool) (flip : Bool)
    (u : Fin n) : Option Bool :=
  if u = y then root else
    if h : ∃ c, Shade a x y B u c then some (h.choose ^^ flip) else none

@[simp] theorem paint_root {n : ℕ} {Q : SimpleGraph (Fin n)} (a : Arrows Q)
    (x y : Fin n) (B : Fin n → Prop) (r : Option Bool) (t : Bool) :
    paint a x y B r t y = r := by
  simp [paint]

theorem Shade.paints {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y z : Fin n} {B : Fin n → Prop} {b : Bool}
    (h : Shade a x y B z b) (r : Option Bool) (t : Bool) :
    paint a x y B r t z = some (b ^^ t) := by
  have ex : ∃ c, Shade a x y B z c := ⟨_, h⟩
  rw [paint, if_neg h.pos.2, dif_pos ex, ex.choose_spec.unique h]

theorem paint_inv {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y z : Fin n} {B : Fin n → Prop} {r : Option Bool} {t : Bool} {b : Bool}
    (nzy : z ≠ y) (h : paint a x y B r t z = some b) :
    ∃ c : Bool, Shade a x y B z c ∧ (c ^^ t) = b := by
  rw [paint, if_neg nzy] at h
  split at h
  · rename_i ex
    exact ⟨_, ex.choose_spec, Option.some.inj h⟩
  contradiction

theorem paint_adj {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y : Fin n} {B : Fin n → Prop} {r : Option Bool} {t : Bool}
    (e : Q.Adj x y) (u : Fin n) (c : Bool)
    (h : paint a x y B r t u = some c) : Q.Adj x u := by
  by_cases nuy : u = y
  · exact nuy.symm ▸ e
  obtain ⟨_, p, _⟩ := paint_inv nuy h
  exact p.pos.1

theorem paint_rule {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y z : Fin n} {B : Fin n → Prop} {r : Option Bool} {t : Bool} {b : Bool}
    (nzy : z ≠ y) (h : paint a x y B r t z = some b) :
    paint a x y B r t (a.f x z) = some (!b) ∨
      (a.f x z = y ∧ B z ∧ b = !t) := by
  obtain ⟨c, p, rfl⟩ := paint_inv nzy h
  rcases p.rule with q | ⟨eq, mem, rfl⟩
  · left
    rw [q.paints]
    cases c <;> cases t <;> rfl
  · exact .inr ⟨eq, mem, by cases t <;> rfl⟩

/-- Successor is injective on a closed ring. -/
theorem Ring.unique {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x z j : Fin n} {S : Fin n → Prop} (r : Ring a x S) (hz : S z) (hj : S j)
    (eq : a.f x z = a.f x j) : z = j := by
  apply Classical.byContradiction
  intro ne
  let W : Fin n → Prop := fun i => S i ∧ i ≠ j
  have m : gcount W < gcount S :=
    gcount_lt (S := W) (T := S) (fun _ h => h.1) j hj (fun h => h.2 rfl)
  let vs := (List.finRange n).filter fun i => decide (S i)
  let verts (P : Fin n → Prop) := (List.finRange n).filter fun i => decide (P i)
  let ws := verts W
  have sub : vs ⊆ ws.map (a.f x) := by
    intro i hi
    have si : S i := by simpa [vs] using hi
    obtain ⟨v, hv, t⟩ := r.prev i si
    by_cases h : v = j
    · subst v
      exact List.mem_map.mpr ⟨z, by simp [ws, verts, W, hz, ne], eq.trans t⟩
    exact List.mem_map.mpr ⟨v, by simp [ws, verts, W, hv, h], t⟩
  have nd : vs.Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  have hvs : vs.length = gcount S := by
    rw [gcount_eq_filter_length S]
  have hws : ws.length = gcount W := by
    rw [gcount_eq_filter_length W]
  rw [hvs, hws] at le
  exact Nat.not_le_of_lt m le

/-- Every cycle position except `y` reaches its predecessor before returning. -/
theorem on_ring {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y z j : Fin n} {S : Fin n → Prop} {B : Fin n → Prop}
    (r : Ring a x S) (hy : S y) (hj : S j) (fj : a.f x j = y)
    (bj : B j) (hz : S z) (nzy : z ≠ y) :
    ∃ b : Bool, Shade a x y B z b := by
  apply Classical.byContradiction
  intro no
  let U : Fin n → Prop := fun u =>
    S u ∧ u ≠ y ∧ ¬ ∃ b, Shade a x y B u b
  have next (u : Fin n) (h : U u) : U (a.f x u) := by
    have neq : a.f x u ≠ y := by
      intro eq
      have uj := r.unique h.1 hj (eq.trans fj.symm)
      exact h.2.2 ⟨true, .last (r.sub _ h.1) h.2.1 eq (uj.symm ▸ bj)⟩
    exact ⟨r.step u h.1, neq, fun ⟨_, p⟩ => h.2.2 ⟨_, .prev (r.sub _ h.1) h.2.1 p⟩⟩
  exact (r.minimal U (fun _ h => h.1) ⟨z, hz, nzy, no⟩ next y hy).2.1 rfl

theorem shade_next {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y j : Fin n} {S : Fin n → Prop} {B : Fin n → Prop}
    (r : Ring a x S) (hy : S y) (hj : S j) (fj : a.f x j = y)
    (bj : B j) : Shade a x y B (a.f x y) false := by
  have e := r.sub _ hy
  have n : a.f x y ≠ y := by
    intro t
    have h := a.turn e
    rw [t] at h
    exact Q.irrefl h
  obtain ⟨b, h⟩ := on_ring r hy hj fj bj (r.step _ hy) n
  cases b
  · exact h
  exfalso
  let c := paint a x y B (some false) false
  apply a.banStar x c (paint_adj e) ⟨y, false, paint_root ..⟩
  intro u b g
  by_cases s : u = y
  · subst u
    change paint a x y B (some false) false y = _ at g
    rw [paint_root] at g
    cases g
    exact h.paints _ _
  rcases paint_rule s g with t | ⟨t, _, rfl⟩
  · exact t
  rw [t]
  exact paint_root ..

/-- An unsigned spoke off the cut either first meets the cycle at `y` or
belongs to a closed region disjoint from the cycle. -/
theorem unshaded {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y z j : Fin n} {S B : Fin n → Prop}
    (r : Ring a x S) (four : Q.CliqueFree 4) (d : graphDegree Q x ≤ 9)
    (hy : S y) (hj : S j) (fj : a.f x j = y) (bj : B j)
    (e : Q.Adj x z) (nzy : z ≠ y) (no : ¬ ∃ b, Shade a x y B z b) :
    Feeds a x S y z := by
  apply Classical.byContradiction
  intro miss
  let U : Fin n → Prop := fun u =>
    Q.Adj x u ∧ u ≠ y ∧ (¬ ∃ b, Shade a x y B u b) ∧
      ¬ Feeds a x S y u
  have off (u : Fin n) (h : U u) (hu : S u) : False :=
    h.2.2.1 (on_ring r hy hj fj bj hu h.2.1)
  have next (u : Fin n) (h : U u) : U (a.f x u) :=
    ⟨a.step _ _ h.1, fun eq => h.2.2.2 (.last h.1 (off _ h) eq),
      fun ⟨_, p⟩ => h.2.2.1 ⟨_, .prev h.1 h.2.1 p⟩,
      fun f => h.2.2.2 (.more h.1 (off _ h) f)⟩
  have bound : gcount U + gcount S ≤ graphDegree Q x := by
    change gcount U + gcount S ≤ gcount (fun u => Q.Adj x u)
    apply gcount_disjoint_le (S := U) (T := S) (U := fun u => Q.Adj x u)
    · intro u h
      exact h.1
    · intro u h
      exact r.sub u h
    · intro u h hS
      exact off u h hS
  have := a.closed_size four (S := U) (fun _ h => h.1) ⟨z, e, nzy, no, miss⟩ next
  have := r.size
  omega

/- ### Feeders and payments -/

namespace Feeds

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
  {x y z t : Fin n} {S : Fin n → Prop}

theorem pos (h : Feeds a x S y z) : Q.Adj x z ∧ ¬ S z := by
  cases h with
  | last e n _ => exact ⟨e, n⟩
  | more e n _ => exact ⟨e, n⟩

theorem tail (h : Feeds a x S y z) (ne : a.f x z ≠ y) :
    Feeds a x S y (a.f x z) := by
  cases h with
  | last _ _ e => exact (ne e).elim
  | more _ _ h => exact h

theorem unique (h : Feeds a x S y z) (hy : S y) (ht : S t)
    (other : Feeds a x S t z) : y = t := by
  induction h with
  | last _ _ eq =>
    cases other with
    | last _ _ eq' => exact eq.symm.trans eq'
    | more _ _ m => exact (m.pos.2 (eq.symm ▸ hy)).elim
  | more _ _ m ih =>
    cases other with
    | last _ _ eq => exact (m.pos.2 (eq.symm ▸ ht)).elim
    | more _ _ n => exact ih n

end Feeds

theorem paid_le {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x : Fin n} {S : Fin n → Prop} (r : Ring a x S)
    (d : graphDegree Q x ≤ 9) :
    gcount (Paid a x S) ≤ graphDegree Q x - 8 := by
  let D : Fin n → Prop := fun u => Q.Adj x u ∧ ¬ S u
  have cap : gcount D + gcount S ≤ graphDegree Q x := by
    change gcount D + gcount S ≤ gcount (fun u => Q.Adj x u)
    apply gcount_disjoint_le (S := D) (T := S) (U := fun u => Q.Adj x u)
    · intro u h
      exact h.1
    · intro u h
      exact r.sub u h
    · intro u h hS
      exact h.2 hS
  have size := r.size
  by_cases ex : ∃ y, Paid a x S y
  · obtain ⟨y, hy, lo⟩ := ex
    have single : gcount (Feeds a x S y) ≤ gcount D := by
      apply gcount_mono
      intro u h
      exact h.pos
    have uniq (t : Fin n) (h : Paid a x S t) : t = y := by
      apply Classical.byContradiction
      intro ne
      have both : gcount (Feeds a x S t) + gcount (Feeds a x S y) ≤ gcount D := by
        apply gcount_disjoint_le
        · intro u e
          exact e.pos
        · intro u e
          exact e.pos
        · intro u e e'
          exact ne (e.unique h.1 hy e')
      have := h.2
      omega
    have bound : gcount (Paid a x S) ≤ gcount (fun t => t = y) :=
      gcount_mono uniq
    rw [gcount_singleton] at bound
    omega
  · rw [gcount_empty (fun y h => ex ⟨y, h⟩)]
    exact Nat.zero_le _

theorem pay {n : ℕ} {Q : SimpleGraph (Fin n)} {a : Arrows Q}
    {x y k : Fin n} {S : Fin n → Prop} (r : Ring a x S)
    (four : Q.CliqueFree 4) (hy : S y) (e : Q.Adj x k) (yk : Q.Adj y k)
    (f : Feeds a x S y k) (ne : a.f x k ≠ y)
    (ne3 : a.f x (a.f x (a.f x k)) ≠ y) : Paid a x S y := by
  let u := a.f x k
  let v := a.f x u
  let w := a.f x v
  have eu : Q.Adj x u := a.step _ _ e
  have ev : Q.Adj x v := a.step _ _ eu
  have ne2 : v ≠ y := by
    intro eq
    have uv : Q.Adj u v := a.turn eu
    exact graphCliqueFour_false four (r.sub y hy) e eu yk (a.turn e) (eq ▸ uv)
  have fu : Feeds a x S y u := f.tail ne
  have fv : Feeds a x S y v := fu.tail ne2
  have fw : Feeds a x S y w := fv.tail ne3
  have diff {i j : Fin n} (ij : Q.Adj i j) : i ≠ j :=
    fun h => Q.irrefl (h ▸ ij)
  have ku : k ≠ u := diff (a.turn e)
  have uv : u ≠ v := diff (a.turn eu)
  have vw : v ≠ w := diff (a.turn ev)
  have kv : k ≠ v := Ne.symm (a.next_ne e)
  have uw : u ≠ w := Ne.symm (a.next_ne eu)
  have kw : k ≠ w := Ne.symm (a.three_ne four e)
  have nd : [k, u, v, w].Nodup := by simp [ku, uv, vw, kv, uw, kw]
  have sub : [k, u, v, w] ⊆
      (List.finRange n).filter (fun i => decide (Feeds a x S y i)) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [List.mem_filter]
    constructor
    · exact List.mem_finRange i
    · rcases hi with rfl | rfl | rfl | rfl <;> simp [f, fu, fv, fw]
  have hle : 4 ≤ ((List.finRange n).filter
      (fun i => decide (Feeds a x S y i))).length :=
    nd.length_le_of_subset sub
  rw [← gcount_eq_filter_length (S := Feeds a x S y)] at hle
  exact ⟨hy, hle⟩

/- ### Ring counting and orientation obligations -/

/-- Explicit ring-counting obligation, the parametric analogue of the
`LowerDensity.ring_count` finite cut count. -/
def RingCountBound {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ (a : Arrows Q) (_h4 : Q.CliqueFree 4) (_eight : MinEight Q)
    (_hi : ∀ x : Fin n, support Q x → graphDegree Q x ≤ 9)
    (_both : ∀ (x y : Fin n) (S T : Fin n → Prop),
      Ring a x S → Ring a y T → S y → T x →
        Paid a x S y ∨ Paid a y T x),
    2 * (order Q : ℤ) ≤ 3 * exc Q

/-- The ring-count bound is discharged for every finite graph: the
degree-nine paid-incidence count follows from the ring/shading machinery and
does not need a separate finite cut obligation.  This is the parametric
version of `LowerDensity.ring_count`. -/
theorem ringCountBound_all {n : ℕ} (Q : SimpleGraph (Fin n)) :
    RingCountBound Q := by
  intro a h4 eight hi both
  have sets (x : Fin n) : ∃ S, support Q x → Ring a x S := by
    by_cases h : support Q x
    · obtain ⟨S,r⟩ := ring a h4 x h
      exact ⟨S, fun _ => r⟩
    · exact ⟨fun _ => False, fun s => (h s).elim⟩
  let S (x : Fin n) := (sets x).choose
  have valid (x) (h : support Q x) : Ring a x (S x) := (sets x).choose_spec h
  let R := fun x y => support Q x ∧ S x y ∧ ¬ Paid a x (S x) y
  let cost := fun x y => keep (R x y) 1
  have lower : total (fun x => 5 * keep (support Q x) 1 - weight Q x) ≤
      total (fun x => total (cost x)) := by
    apply total_le
    intro x
    unfold cost
    rw [total_indicator]
    by_cases h : support Q x
    · have cov : gcount (S x) ≤ gcount (R x) + gcount (Paid a x (S x)) := by
        apply gcount_cover_le
        intro y hy
        by_cases p : Paid a x (S x) y
        · exact .inr p
        · exact .inl ⟨h, hy, p⟩
      have := paid_le (valid x h) (hi x h)
      have := (valid x h).size
      have := eight x h
      simp only [weight, keep, if_pos h]
      omega
    · have hzero : graphDegree Q x = 0 := support_ne_zero_of_not h
      simp [weight, keep, h, hzero]
  have edge {x y} (h : R x y) : Q.Adj x y := (valid x h.1).sub _ h.2.1
  have upper : total (fun x => total (cost x)) + total (fun y => total fun x => cost x y) ≤
      total (fun x => (graphDegree Q x : ℤ)) := by
    rw [← total_add]
    apply total_le
    intro x
    have hdeg : (graphDegree Q x : ℤ) = total (fun y => keep (Q.Adj x y) 1) := by
      rw [total_indicator]
      simp [graphDegree, gcount, graphSupport]
    rw [hdeg]
    rw [← total_add]
    apply total_le
    intro y
    by_cases h : R x y
    · have no : ¬ R y x := fun g =>
        (both x y _ _ (valid x h.1) (valid y g.1) h.2.1 g.2.1).elim h.2.2 g.2.2
      simp [cost, keep, h, no, edge h]
    · by_cases g : R y x
      · simp [cost, keep, h, g, Q.adj_symm (edge g)]
      · simp only [cost, keep, if_neg h, if_neg g]
        split <;> omega
  rw [← transpose cost] at upper
  have hupper : 2 * total (fun x => total (cost x)) ≤ twice Q := by
    have heq : total (fun x => (graphDegree Q x : ℤ)) = twice Q := rfl
    rw [heq] at upper
    omega
  rw [total_sub, total_mul, total_indicator, sum_weight] at lower
  unfold exc at *
  rw [order_support_eq (Q := Q)] at *
  omega

/-- Parametric ring count from the discharged ring-count bound. -/
theorem ring_count {n : ℕ} {Q : SimpleGraph (Fin n)}
    (a : Arrows Q) (h4 : Q.CliqueFree 4)
    (eight : MinEight Q)
    (hi : ∀ x : Fin n, support Q x → graphDegree Q x ≤ 9)
    (both : ∀ (x y : Fin n) (S T : Fin n → Prop),
      Ring a x S → Ring a y T → S y → T x →
        Paid a x S y ∨ Paid a y T x) :
    2 * (order Q : ℤ) ≤ 3 * exc Q :=
  ringCountBound_all Q a h4 eight hi both

/-- Ordered edge count of a graph. -/
noncomputable def edges {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  total fun x => total fun y => keep (Q.Adj x y ∧ x < y) 1

/-- Ordered increasing triangle count of a graph. -/
noncomputable def triangles {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  total fun x => total fun y => total fun z =>
    keep (x.val < y.val ∧ y.val < z.val ∧
      (Q.Adj x y ∧ Q.Adj y z ∧ Q.Adj z x)) 1

/-- Explicit equality-orientation obligation: at triangle equality, a
minimal graph admits an arrow orientation. -/
def OrientationAtEquality {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ∀ _m : Minimal Q, triangles Q = edges Q → Nonempty (Arrows Q)

/-- Parametric orientation transfer (`LowerDensity.orientation`). -/
theorem orientation {n : ℕ} {Q : SimpleGraph (Fin n)}
    (obs : OrientationAtEquality Q) (m : Minimal Q)
    (eq : triangles Q = edges Q) : Nonempty (Arrows Q) :=
  obs m eq

/- ### Packaged main results -/

/-- Parametric density tables, packaging the local price-test census for all
minimal graphs. -/
structure Tables : Prop where
  testData : ∀ {n : ℕ} {Q : SimpleGraph (Fin n)}, Minimal Q → PriceTests Q

/-- Every minimal graph receives the local price tests from `Tables`. -/
theorem Tables.tests {n : ℕ} {Q : SimpleGraph (Fin n)}
    (t : Tables) (_k : Q.CliqueFree 4) (m : Minimal Q) : PriceTests Q :=
  t.testData m

/-- Price tests on every witness of the ambient graph. -/
theorem Tables.localTests {n : ℕ} {G : SimpleGraph (Fin n)}
    (t : Tables) (_h4 : G.CliqueFree 4) : LocalTests G :=
  fun _ w => t.testData w.2

/-- Weak price and strict density at a witness of order at most `37`. -/
theorem Tables.density {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (t : Tables) (_h4 : G.CliqueFree 4)
    (_cap : graphCap G (degreeCap n)) (w : Witness G Q)
    (small : order Q ≤ 37) :
    760 * (order Q : ℤ) ≤ 1524 * exc Q ∧ (order Q : ℤ) < 2 * exc Q := by
  have tests := t.testData w.2
  exact ⟨weakPrice w tests, individual w tests small⟩

/-- Live strictness from the tables and a support bound. -/
theorem Tables.live {n : ℕ} {G : SimpleGraph (Fin n)}
    (t : Tables) (Y : Fin n → Prop) (h4 : G.CliqueFree 4)
    (smallSupport : supportSize G ≤ 37) (fl : OrderFloor G 24)
    (smallLive : gcount (Erdos151.GeneralLocal.live G Y) ≤ 37)
    (bad : ¬ GraphColourable (inherited G Y)) :
    (gcount (Erdos151.GeneralLocal.live G Y) : ℤ) <
      2 * exc (Erdos151.GeneralLocal.liveJ G Y) :=
  liveTransfer h4 Y fl smallLive
    (strict smallSupport (t.localTests h4)) bad

/-- Parametric packaged `original` theorem (`LowerDensity.original`). -/
theorem original {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (fl : OrderFloor G 27)
    (small : supportSize G ≤ 37) (t : Tables)
    (rank : RankBound G 26 31 18 64 102) (gain : ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G) :
    (supportSize G : ℤ) < 2 * exc (J G) ∧
      18 ≤ exc (J G) ∧
      (exc (J G) ≤ 20 →
        (∀ Q : SimpleGraph (Fin n), Witness G Q → order Q = supportSize G) ∧
        (∀ x : Fin n, active G x →
          GraphColourable (inherited G (fun y => y ≠ x)))) ∧
      (exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G) := by
  have tests := t.localTests h4
  have htrans := transfer_of_gain h4 bad fl small gain (strict small tests)
  obtain ⟨Q, w⟩ := (Erdos151.GeneralLower.noncolourable_iff_witness).mp bad
  have h18 := atLeast18 h4 fl rank w htrans
  refine ⟨htrans, h18, ?_, ?_⟩
  · intro e
    exact smallExcess fl small tests gain e
  · intro e
    exact skipDirect h4 fl rank gain bad e

/-- Packaged `Tables.original` form. -/
theorem Tables.original {n : ℕ} {G : SimpleGraph (Fin n)}
    (t : Tables) (h4 : G.CliqueFree 4) (fl : OrderFloor G 27)
    (small : supportSize G ≤ 37)
    (rank : RankBound G 26 31 18 64 102) (gain : ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G) :
    (supportSize G : ℤ) < 2 * exc (J G) ∧
      18 ≤ exc (J G) ∧
      (exc (J G) ≤ 20 →
        (∀ Q : SimpleGraph (Fin n), Witness G Q → order Q = supportSize G) ∧
        (∀ x : Fin n, active G x →
          GraphColourable (inherited G (fun y => y ≠ x)))) ∧
      (exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G) :=
  Erdos151.GeneralLocal.original h4 fl small t rank gain bad

/- ### Exact order-67 specializations -/

theorem span_at_67 {G : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27) (gain : ProperGain G) (low : Individual14 G)
    (e : exc (J G) ≤ 20) :
    ∀ Q : SimpleGraph (Fin 67), Witness G Q → order Q = supportSize G :=
  span fl gain low e

theorem span24_at_67 {G Q : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27) (rank : RankBound G 26 31 18 64 102)
    (large : LargeTests G) (gain : ProperGain G)
    (e : exc (J G) ≤ 24) (w : Witness G Q) :
    support Q = active G :=
  span24 fl rank large gain e w

theorem delete24_at_67 {G : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102) (large : LargeTests G)
    (gain : ProperGain G) (e : exc (J G) ≤ 24)
    {x : Fin 67} (hx : active G x) :
    GraphColourable (inherited G (fun y => y ≠ x)) :=
  delete24 fl rank large gain e hx

theorem skipMiddle_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (rank : RankBound G 26 31 18 64 102)
    (e : exc (J G) ≤ 18)
    (spanAll : ∀ Q : SimpleGraph (Fin 67), Witness G Q → order Q = supportSize G)
    (bad : ¬ Erdos151.General.Colourable G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
  skipMiddle h4 rank e spanAll bad

theorem skipDirect_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (fl : OrderFloor G 27)
    (rank : RankBound G 26 31 18 64 102) (gain : ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G)
    (e : exc (J G) ≤ 18) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G :=
  skipDirect h4 fl rank gain bad e

theorem deleteActive_at_67 {G : SimpleGraph (Fin 67)}
    (fl : OrderFloor G 27) (gain : ProperGain G)
    (low : Individual14 G) (e : exc (J G) ≤ 20)
    {x : Fin 67} (hx : active G x) :
    GraphColourable (inherited G (fun y => y ≠ x)) :=
  deleteActive fl gain low e hx

theorem deleteLive_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (Y : Fin 67 → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (low : Individual14 G) (e : exc (liveJ G Y) ≤ 20)
    {x : Fin 67} (hx : live G Y x) :
    GraphColourable (inherited G (fun v => Y v ∧ v ≠ x)) :=
  deleteLive h4 Y fl small low e hx

theorem liveInside_at_67 {G Q : SimpleGraph (Fin 67)} {Y : Fin 67 → Prop}
    (w : Witness G Q) (s : Supported Q Y) : Sub Q (liveJ G Y) :=
  liveInside w s

theorem liveOrder_at_67 {G : SimpleGraph (Fin 67)} {Y : Fin 67 → Prop} :
    order (liveJ G Y) = gcount (live G Y) :=
  liveOrder

theorem liveGain_at_67 {G Q : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (Y : Fin 67 → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (w : Witness G Q) (s : Supported Q Y)
    (omits : ∃ x : Fin 67, live G Y x ∧ ¬ support Q x) :
    exc Q + 8 ≤ exc (liveJ G Y) :=
  liveGain h4 Y fl small w s omits

theorem liveSpan_at_67 {G Q : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (Y : Fin 67 → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (low : Individual14 G) (e : exc (liveJ G Y) ≤ 20)
    (w : Witness G Q) (s : Supported Q Y) :
    support Q = live G Y :=
  liveSpan h4 Y fl small low e w s

theorem liveAlternatives_at_67 {G Q : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (Y : Fin 67 → Prop)
    (fl : OrderFloor G 24) (small : gcount (live G Y) ≤ 37)
    (w : Witness G Q) (s : Supported Q Y) :
    ((gcount (live G Y) ≤ order Q) ∧ exc Q ≤ exc (liveJ G Y)) ∨
      (24 ≤ order Q ∧ exc Q + 8 ≤ exc (liveJ G Y)) :=
  liveAlternatives h4 Y fl small w s

theorem liveTransfer_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (Y : Fin 67 → Prop)
    (fl : OrderFloor G 24)
    (small : gcount (live G Y) ≤ 37) (den : Strict G)
    (bad : ¬ GraphColourable (inherited G Y)) :
    (gcount (live G Y) : ℤ) < 2 * exc (liveJ G Y) :=
  liveTransfer h4 Y fl small den bad

theorem liveWeak_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (Y : Fin 67 → Prop)
    (fl : OrderFloor G 24)
    (small : gcount (live G Y) ≤ 37) (den : WeakPrice G)
    (bad : ¬ GraphColourable (inherited G Y)) :
    760 * (gcount (live G Y) : ℤ) ≤ 1524 * exc (liveJ G Y) :=
  liveWeak h4 Y fl small den bad

theorem crossingCharge_at_67 {H Q R : SimpleGraph (Fin 67)}
    (floor : MinEight H) (q : Sub Q H) (r : Sub R H) :
    mass R (support Q) (complement (support Q)) ≤ exc H - exc Q :=
  crossingCharge floor q r

theorem cutEight_at_67 {G R : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cut : CutEight G) (w : Witness G R)
    (S : Fin 67 → Prop)
    (a : ∃ x : Fin 67, support R x ∧ S x)
    (b : ∃ x : Fin 67, support R x ∧ ¬ S x) :
    8 ≤ mass R S (complement S) :=
  cutEight h4 cut w S a b

/-- Exact order-67 specialization of the unconditional cut-eight bound. -/
theorem cutEight_free_at_67 {G R : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (w : Witness G R)
    (S : Fin 67 → Prop)
    (a : ∃ x : Fin 67, support R x ∧ S x)
    (b : ∃ x : Fin 67, support R x ∧ ¬ S x) :
    8 ≤ mass R S (complement S) :=
  cutEight_free h4 w S a b

theorem crossingGain_at_67 {G Q R : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (wr : Witness G R)
    {S : Fin 67 → Prop}
    (q : Sub Q (inherited G S)) (r : Sub R (inherited G S))
    (floor : ∀ v : Fin 67, S v → 8 ≤ graphDegree (inherited G S) v)
    (room : gcount S < order Q + order R)
    (off : ∃ x : Fin 67, support R x ∧ ¬ support Q x) :
    exc Q + 8 ≤ exc (inherited G S) :=
  crossingGain h4 wr q r floor room off

theorem ring_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    (k : Q.CliqueFree 4) (x : Fin 67) (hx : support Q x) :
    ∃ S : Fin 67 → Prop, Ring a x S :=
  ring a k x hx

theorem ring_count_at_67 {Q : SimpleGraph (Fin 67)}
    (a : Arrows Q) (h4 : Q.CliqueFree 4)
    (eight : MinEight Q)
    (hi : ∀ x : Fin 67, support Q x → graphDegree Q x ≤ 9)
    (both : ∀ (x y : Fin 67) (S T : Fin 67 → Prop),
      Ring a x S → Ring a y T → S y → T x →
        Paid a x S y ∨ Paid a y T x) :
    2 * (order Q : ℤ) ≤ 3 * exc Q :=
  ring_count a h4 eight hi both

/-- Exact order-67 specialization of the unconditional ring-count bound. -/
theorem ringCountBound_all_at_67 {Q : SimpleGraph (Fin 67)} :
    RingCountBound Q :=
  ringCountBound_all Q

theorem orientation_at_67 {Q : SimpleGraph (Fin 67)}
    (obs : OrientationAtEquality Q) (m : Minimal Q)
    (eq : triangles Q = edges Q) : Nonempty (Arrows Q) :=
  orientation obs m eq

theorem Arrows.turn_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    {x y : Fin 67} (e : Q.Adj x y) : Q.Adj y (a.f x y) :=
  a.turn e

theorem Arrows.banStar_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    (x : Fin 67) (c : Fin 67 → Option Bool)
    (adj : ∀ u b, c u = some b → Q.Adj x u)
    (nonempty : ∃ u b, c u = some b)
    (opp : ∀ u b, c u = some b → c (a.f x u) = some (!b)) : False :=
  a.banStar x c adj nonempty opp

theorem Arrows.four_ne_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    {x y : Fin 67} (e : Q.Adj x y) :
    a.f x (a.f x (a.f x (a.f x y))) ≠ y :=
  a.four_ne e

theorem Arrows.next_ne_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    {x y : Fin 67} (e : Q.Adj x y) : a.f x (a.f x y) ≠ y :=
  a.next_ne e

theorem Arrows.three_ne_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    (k : Q.CliqueFree 4) {x y : Fin 67} (e : Q.Adj x y) :
    a.f x (a.f x (a.f x y)) ≠ y :=
  a.three_ne k e

theorem Arrows.closed_size_at_67 {Q : SimpleGraph (Fin 67)} (a : Arrows Q)
    (k : Q.CliqueFree 4) {x : Fin 67} {S : Fin 67 → Prop}
    (sub : ∀ u, S u → Q.Adj x u) (inh : ∃ v, S v)
    (step : ∀ u, S u → S (a.f x u)) : 5 ≤ gcount S :=
  a.closed_size k sub inh step

theorem Shade.pos_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {B : Fin 67 → Prop} {b : Bool}
    (h : Shade a x y B z b) : Q.Adj x z ∧ z ≠ y :=
  h.pos

theorem Shade.unique_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {B : Fin 67 → Prop} {b c : Bool}
    (h : Shade a x y B z b) (g : Shade a x y B z c) : b = c :=
  h.unique g

theorem Shade.rule_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {B : Fin 67 → Prop} {b : Bool}
    (h : Shade a x y B z b) :
    Shade a x y B (a.f x z) (!b) ∨ (a.f x z = y ∧ B z ∧ b = true) :=
  h.rule

theorem Shade.paints_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {B : Fin 67 → Prop} {b : Bool}
    (h : Shade a x y B z b) (r : Option Bool) (t : Bool) :
    paint a x y B r t z = some (b ^^ t) :=
  h.paints r t

theorem Shade.mono_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {B C : Fin 67 → Prop} {b : Bool}
    (h : Shade a x y B z b) (sub : ∀ u, B u → C u) :
    Shade a x y C z b :=
  h.mono sub

theorem Ring.unique_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x z j : Fin 67} {S : Fin 67 → Prop} (r : Ring a x S)
    (hz : S z) (hj : S j) (eq : a.f x z = a.f x j) : z = j :=
  r.unique hz hj eq

theorem on_ring_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z j : Fin 67} {S B : Fin 67 → Prop}
    (r : Ring a x S) (hy : S y) (hj : S j) (fj : a.f x j = y)
    (bj : B j) (hz : S z) (nzy : z ≠ y) :
    ∃ b : Bool, Shade a x y B z b :=
  on_ring r hy hj fj bj hz nzy

theorem shade_next_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y j : Fin 67} {S B : Fin 67 → Prop}
    (r : Ring a x S) (hy : S y) (hj : S j) (fj : a.f x j = y)
    (bj : B j) : Shade a x y B (a.f x y) false :=
  shade_next r hy hj fj bj

theorem unshaded_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z j : Fin 67} {S B : Fin 67 → Prop}
    (r : Ring a x S) (four : Q.CliqueFree 4) (d : graphDegree Q x ≤ 9)
    (hy : S y) (hj : S j) (fj : a.f x j = y) (bj : B j)
    (e : Q.Adj x z) (nzy : z ≠ y) (no : ¬ ∃ b, Shade a x y B z b) :
    Feeds a x S y z :=
  unshaded r four d hy hj fj bj e nzy no

theorem Feeds.pos_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {S : Fin 67 → Prop} (h : Feeds a x S y z) :
    Q.Adj x z ∧ ¬ S z :=
  h.pos

theorem Feeds.tail_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z : Fin 67} {S : Fin 67 → Prop}
    (h : Feeds a x S y z) (ne : a.f x z ≠ y) :
    Feeds a x S y (a.f x z) :=
  h.tail ne

theorem Feeds.unique_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y z t : Fin 67} {S : Fin 67 → Prop}
    (h : Feeds a x S y z) (hy : S y) (ht : S t)
    (other : Feeds a x S t z) : y = t :=
  h.unique hy ht other

theorem paid_le_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x : Fin 67} {S : Fin 67 → Prop} (r : Ring a x S)
    (d : graphDegree Q x ≤ 9) :
    gcount (Paid a x S) ≤ graphDegree Q x - 8 :=
  paid_le r d

theorem pay_at_67 {Q : SimpleGraph (Fin 67)} {a : Arrows Q}
    {x y k : Fin 67} {S : Fin 67 → Prop} (r : Ring a x S)
    (four : Q.CliqueFree 4) (hy : S y) (e : Q.Adj x k) (yk : Q.Adj y k)
    (f : Feeds a x S y k) (ne : a.f x k ≠ y)
    (ne3 : a.f x (a.f x (a.f x k)) ≠ y) : Paid a x S y :=
  pay r four hy e yk f ne ne3

theorem Tables.tests_at_67 {Q : SimpleGraph (Fin 67)}
    (t : Tables) (k : Q.CliqueFree 4) (m : Minimal Q) : PriceTests Q :=
  Tables.tests t k m

theorem Tables.localTests_at_67 (t : Tables) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) : LocalTests G :=
  t.localTests h4

theorem Tables.density_at_67 (t : Tables) {G Q : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (degreeCap 67))
    (w : Witness G Q) (small : order Q ≤ 37) :
    760 * (order Q : ℤ) ≤ 1524 * exc Q ∧ (order Q : ℤ) < 2 * exc Q :=
  t.density h4 cap w small

theorem Tables.live_at_67 (t : Tables) {G : SimpleGraph (Fin 67)}
    (Y : Fin 67 → Prop) (h4 : G.CliqueFree 4)
    (smallSupport : supportSize G ≤ 37) (fl : OrderFloor G 24)
    (smallLive : gcount (Erdos151.GeneralLocal.live G Y) ≤ 37)
    (bad : ¬ GraphColourable (inherited G Y)) :
    (gcount (Erdos151.GeneralLocal.live G Y) : ℤ) <
      2 * exc (Erdos151.GeneralLocal.liveJ G Y) :=
  t.live Y h4 smallSupport fl smallLive bad

theorem original_at_67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (fl : OrderFloor G 27)
    (small : supportSize G ≤ 37) (t : Tables)
    (rank : RankBound G 26 31 18 64 102) (gain : ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G) :
    (supportSize G : ℤ) < 2 * exc (J G) ∧
      18 ≤ exc (J G) ∧
      (exc (J G) ≤ 20 →
        (∀ Q : SimpleGraph (Fin 67), Witness G Q → order Q = supportSize G) ∧
        (∀ x : Fin 67, active G x →
          GraphColourable (inherited G (fun y => y ≠ x)))) ∧
      (exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G) :=
  Erdos151.GeneralLocal.original h4 fl small t rank gain bad

theorem Tables.original_at_67 (t : Tables) {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (fl : OrderFloor G 27)
    (small : supportSize G ≤ 37)
    (rank : RankBound G 26 31 18 64 102) (gain : ProperGain G)
    (bad : ¬ Erdos151.General.Colourable G) :
    (supportSize G : ℤ) < 2 * exc (J G) ∧
      18 ≤ exc (J G) ∧
      (exc (J G) ≤ 20 →
        (∀ Q : SimpleGraph (Fin 67), Witness G Q → order Q = supportSize G) ∧
        (∀ x : Fin 67, active G x →
          GraphColourable (inherited G (fun y => y ≠ x)))) ∧
      (exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G) :=
  t.original h4 fl small rank gain bad

end Erdos151.GeneralLocal
