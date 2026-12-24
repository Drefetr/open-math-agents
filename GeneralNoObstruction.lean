import GeneralColourability
import GeneralLower
import GeneralLocal
import GeneralLocal28
import GeneralRecurrence
import GeneralAllowance
import GeneralContactEstimates
import order67_lean.adapters.Basic
import order67_lean.adapters.Graph
import order67_lean.reduction.Stages
import Mathlib

/-! # Parametric reduction and derivation of `NoObstruction n`

This module formalizes the n-parametric counterpart of the order-67 chain

* `Threshold.exclude_original` / `Reduction.reduce67`;
* `Master.coreReduced` / `Master.noObstruction`;
* `Master.dispatch` (the high-count exclusions `33` through `39`);
* the reduced endpoint exclusion (`highCount ≤ 25` at order 67).

The order-67 reduction is generic in the vertex type up to its fixed
order-67 cap constant.  Here the sign-trimming and gap-completion stages of
`order67_lean/reduction/Stages.lean` are reused directly on a general
`SimpleGraph (Fin n)` with the cap `safeSetCap n = H n - 1`.  The resulting
`ReductionOutput` preserves the capped noncolourable hypothesis and turns a
host into a completed, no-signing host with at least as many high vertices.

The remaining high-count exclusions and the reduced endpoint are explicit
fields of `GeneralLower.Lower n`, and the late-region floor/upper bounds are
explicit fields of `GeneralLocal28.Local28 n`.  Consequently `NoObstruction n`
is derived from `GeneralLocal.Local n`, `GeneralLower.Lower n`, and
`GeneralLocal28.Local28 n`; it is no longer an independent input hypothesis.
The reduced `GeneralLocal.Local n` carries graph-level path-rank and room
contact families (`PathRankContact`, `RoomContact`) and the local price-test
input; the catalogues (`PathRankCatalogue`, `RoomCatalogue`) are derived
certificates, and the five density, gain, and transfer fields are discharged
parametrically and reconstructed by `Local.toDensity`.
-/

namespace Erdos151.GeneralNoObstruction

open SimpleGraph
open Erdos151.General
open Erdos151.GeneralContactEstimates
open Erdos151.GeneralLower
open scoped Classical

/-- Output of the general sign-trimming and gap-completion reduction.

This mirrors the fields of `Erdos151.Order67.Threshold.Output` that are
needed for the obstruction exclusion: the reduced host is still `K₄`-free,
capped at `safeSetCap n`, noncolourable, completed, has no admissible
signing, and its high count (measured at `highDegreeThreshold n = H n - 8`)
is at least that of the source. -/
structure ReductionOutput {n : ℕ} (G F : SimpleGraph (Fin n)) : Prop where
  target_free : F.CliqueFree 4
  target_cap : graphCap F (safeSetCap n)
  target_bad : ¬ Colourable F
  noSigning : GeneralLower.NoSigning F
  complete : GeneralLower.Complete F
  highCount_le : graphHighCount G ≤ graphHighCount F
  bare_mono : ∀ ⦃x y⦄, graphBare G x y → graphBare F x y

/-- Predicate cardinality agrees with the order-67 reduction `count`. -/
theorem gcount_eq_reduction_count {n : ℕ} (A : Fin n → Prop) :
    gcount A = Erdos151.Order67.Reduction.count A := by
  simpa [gcount, graphSupport, Erdos151.Order67.Adapters.collect]
    using Erdos151.Order67.Adapters.card_collect A

/-- Predicate safe sets agree between `graphSafe` and the reduction `Safe`. -/
theorem graphSafe_iff_reductionSafe {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Fin n → Prop) :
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

/-- Bare edges agree with the reduction `Bare` predicate. -/
theorem graphBare_iff_reductionBare {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : Fin n) :
    graphBare G x y ↔
      Erdos151.Order67.Reduction.Bare
        (Erdos151.Order67.Adapters.ofSimple G) x y :=
  Iff.rfl

/-- The safe-set cap is the reduction `Cap` statement at arbitrary `C`. -/
theorem graphCap_iff_reductionCap {n : ℕ} (G : SimpleGraph (Fin n)) (C : ℕ) :
    graphCap G C ↔
      ∀ A : Fin n → Prop,
        Erdos151.Order67.Reduction.Safe
            (Erdos151.Order67.Adapters.ofSimple G) A →
          Erdos151.Order67.Reduction.count A ≤ C := by
  constructor
  · intro cap A hA
    have h := cap A ((graphSafe_iff_reductionSafe G A).mpr hA)
    rw [gcount_eq_reduction_count A] at h
    exact h
  · intro cap A hA
    have h := cap A ((graphSafe_iff_reductionSafe G A).mp hA)
    rw [gcount_eq_reduction_count A]
    exact h

/-- Colourability agrees with the reduction colourability of the marked graph. -/
theorem colourable_iff_reductionColourable {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    Colourable G ↔
      Erdos151.Order67.Reduction.Colourable
        (Erdos151.Order67.Reduction.marked
          (Erdos151.Order67.Adapters.ofSimple G)) := by
  constructor
  · rintro ⟨c, hsymm, htri⟩
    exact ⟨c, hsymm, htri⟩
  · rintro ⟨c, hsymm, htri⟩
    exact ⟨c, hsymm, htri⟩

/-- The `NoSigning` predicates agree between the general layer and the
order-67 adapter presentation. -/
theorem noSigning_iff_adapters {n : ℕ} (G : SimpleGraph (Fin n)) :
    GeneralLower.NoSigning G ↔
      Erdos151.Order67.Adapters.NoSigning G :=
  Iff.rfl

/-- Monotonicity of bare degree under inclusion of bare edges. -/
theorem graphBareDegree_mono {n : ℕ} {G F : SimpleGraph (Fin n)}
    (hb : ∀ ⦃x y⦄, graphBare G x y → graphBare F x y) (v : Fin n) :
    graphBareDegree G v ≤ graphBareDegree F v := by
  classical
  unfold graphBareDegree
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hb hu

/-- Monotonicity of the general high count under inclusion of bare edges. -/
theorem graphHighCount_mono {n : ℕ} {G F : SimpleGraph (Fin n)}
    (hb : ∀ ⦃x y⦄, graphBare G x y → graphBare F x y) :
    graphHighCount G ≤ graphHighCount F := by
  classical
  unfold graphHighCount gcount graphSupport
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact Nat.le_trans hv (graphBareDegree_mono hb v)

/-- General sign-trimming and gap-completion reduction.

This is the parametric analogue of `Erdos151.Order67.Reduction.reduce`
(and of `Adapters.reduce67`), with the cap `safeSetCap n` instead of the
fixed order-67 cap `13` and with the general high-degree threshold
`highDegreeThreshold n = H n - 8`.  No finite price table or order-67
constant enters the proof. -/
theorem reduction_exists {n : ℕ} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n))
    (bad : ¬ Colourable G) :
    ∃ F : SimpleGraph (Fin n), ReductionOutput G F := by
  classical
  let G0 : Erdos151.Order67.Reduction.Graph (Fin n) :=
    Erdos151.Order67.Adapters.ofSimple G
  obtain ⟨J, tr, stopJ⟩ :=
    Erdos151.Order67.Reduction.sign_until_stable G0
  obtain ⟨H, fill, doneH⟩ :=
    Erdos151.Order67.Reduction.complete_gaps J
  let F : SimpleGraph (Fin n) := Erdos151.Order67.Adapters.toSimple H
  have hof : Erdos151.Order67.Adapters.ofSimple F = H :=
    Erdos151.Order67.Adapters.ofSimple_toSimple H
  have h4G0 : Erdos151.Order67.Reduction.K4Free G0 :=
    (Erdos151.Order67.Adapters.k4free_iff (G := G)).mpr h4
  have h4J : Erdos151.Order67.Reduction.K4Free J :=
    h4G0.mono tr.sub
  have h4H : Erdos151.Order67.Reduction.K4Free H :=
    fill.k4free h4J
  have target_free : F.CliqueFree 4 := by
    apply (Erdos151.Order67.Adapters.k4free_iff (G := F)).mp
    simpa [F, hof] using h4H
  have safe_transfer : ∀ A : Fin n → Prop,
      graphSafe F A → graphSafe G A := by
    intro A hA
    have hA' : Erdos151.Order67.Reduction.Safe
        (Erdos151.Order67.Adapters.ofSimple F) A :=
      (graphSafe_iff_reductionSafe F A).mp hA
    have hAH : Erdos151.Order67.Reduction.Safe H A := by
      simpa [hof] using hA'
    have hAJ : Erdos151.Order67.Reduction.Safe J A := fill.safe hAH
    have hAG0 : Erdos151.Order67.Reduction.Safe G0 A := tr.safe hAJ
    exact (graphSafe_iff_reductionSafe G A).mpr (by simpa [G0] using hAG0)
  have target_cap : graphCap F (safeSetCap n) := by
    intro A hA
    exact cap A (safe_transfer A hA)
  have badG0 : ¬ Erdos151.Order67.Reduction.Colourable
      (Erdos151.Order67.Reduction.marked G0) := by
    intro hc
    exact bad ((colourable_iff_reductionColourable G).mpr hc)
  have hG0w : ∃ Q, Erdos151.Order67.Reduction.Witness G0 Q :=
    (Erdos151.Order67.Reduction.noncolourable_iff_witness (G := G0)).mp badG0
  obtain ⟨Q, wQ⟩ := hG0w
  have hJw : ∃ Q, Erdos151.Order67.Reduction.Witness J Q :=
    ⟨Q, (tr.witness_iff Q).mpr wQ⟩
  have badJ_marked : ¬ Erdos151.Order67.Reduction.Colourable
      (Erdos151.Order67.Reduction.marked J) := by
    intro hc
    exact ((Erdos151.Order67.Reduction.noncolourable_iff_witness
      (G := J)).mpr hJw) hc
  have badH_marked : ¬ Erdos151.Order67.Reduction.Colourable
      (Erdos151.Order67.Reduction.marked H) := by
    intro hc
    apply badJ_marked
    rwa [fill.marked_eq] at hc
  have target_bad : ¬ Colourable F := by
    intro hc
    apply badH_marked
    have hc' : Erdos151.Order67.Reduction.Colourable
        (Erdos151.Order67.Reduction.marked
          (Erdos151.Order67.Adapters.ofSimple F)) :=
      (colourable_iff_reductionColourable F).mp hc
    simpa [hof] using hc'
  have stopH : Erdos151.Order67.Reduction.NoSigning H := by
    have h : Erdos151.Order67.Reduction.NoSigning H ↔
        Erdos151.Order67.Reduction.NoSigning J := fill.noSigning_iff
    exact h.mpr stopJ
  have target_noSigning : GeneralLower.NoSigning F := by
    have hred : Erdos151.Order67.Reduction.NoSigning
        (Erdos151.Order67.Adapters.ofSimple F) := by
      simpa [hof] using stopH
    exact (noSigning_iff_adapters F).mp
      ((Erdos151.Order67.Adapters.noSigning_iff (G := F)).mp hred)
  have target_complete : GeneralLower.Complete F := by
    intro x y hne hna
    have hred : Erdos151.Order67.Reduction.Complete
        (Erdos151.Order67.Adapters.ofSimple F) := by
      simpa [hof] using doneH
    obtain ⟨z, hzx, hzy⟩ := hred x y hne hna
    exact ⟨z, F.adj_symm hzx, F.adj_symm hzy⟩
  have bare_mono : ∀ ⦃x y : Fin n⦄, graphBare G x y → graphBare F x y := by
    intro x y hxy
    have hG0 : Erdos151.Order67.Reduction.Bare G0 x y :=
      (graphBare_iff_reductionBare G x y).mp hxy
    have hJ : Erdos151.Order67.Reduction.Bare J x y := tr.bare hG0
    have hH : Erdos151.Order67.Reduction.Bare H x y := fill.bare hJ
    have hred : Erdos151.Order67.Reduction.Bare
        (Erdos151.Order67.Adapters.ofSimple F) x y := by
      simpa [hof] using hH
    exact (graphBare_iff_reductionBare F x y).mpr hred
  have target_highCount : graphHighCount G ≤ graphHighCount F :=
    graphHighCount_mono bare_mono
  exact ⟨F, ⟨target_free, target_cap, target_bad, target_noSigning,
    target_complete, target_highCount, bare_mono⟩⟩

/-- Parametric counterpart of `Erdos151.Order67.Master.dispatch`.

The completed host has already been shown to lie in the high-count window
`[highCountThreshold n, highCountThreshold n + 6]`; the seven explicit
dispatch exclusions in `LowerWithParams P` contradict each possible value. -/
theorem dispatch {n : ℕ} {P : GeneralLower.FactsParams n}
    {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : GeneralLower.Links G r}
    (lower : GeneralLower.LowerWithParams P)
    (sd : GeneralLower.StageData (P := P) L)
    (fl : GeneralLower.OrderFloor G (P.orderFloor + 1))
    (lo : highCountThreshold n ≤ graphHighCount G)
    (hi : graphHighCount G ≤ highCountThreshold n + 6) : False := by
  by_cases h0 : graphHighCount G = highCountThreshold n
  · exact lower.excludeHigh0 sd fl h0
  by_cases h1 : graphHighCount G = highCountThreshold n + 1
  · exact lower.excludeHigh1 sd fl h1
  by_cases h2 : graphHighCount G = highCountThreshold n + 2
  · exact lower.excludeHigh2 sd fl h2
  by_cases h3 : graphHighCount G = highCountThreshold n + 3
  · exact lower.excludeHigh3 sd fl h3
  by_cases h4 : graphHighCount G = highCountThreshold n + 4
  · exact lower.excludeHigh4 sd fl h4
  by_cases h5 : graphHighCount G = highCountThreshold n + 5
  · exact lower.excludeHigh5 sd fl h5
  have h6 : graphHighCount G = highCountThreshold n + 6 := by omega
  exact lower.excludeHigh6 sd fl h6

/-- Derivation of `NoObstruction n` from the three structured input groups.

The proof follows the order-67 `Master.coreReduced` architecture:

1. reduce any capped noncolourable host `G` to a completed, no-signing host
   `F` with the same cap and at least as many highs (`reduction_exists`);
2. exclude the reduced endpoint `highCount F ≤ h - 8` using `lower.endpoint`;
3. apply `lower33` to obtain `h ≤ highCount F`;
4. apply the late-region floor and upper bounds from `local28`;
5. derive `Facts` from `local`, package completed links from `lower.completed`
   together with the contact/allowance data through `StageData`, and invoke
   the dispatch exclusions `excludeHigh0` through `excludeHigh6`. -/
theorem coreReduced (n : ℕ)
    (locData : GeneralLocal.Local n)
    (lower : GeneralLower.Lower n)
    (local28 : GeneralLocal28.Local28 n) :
    NoObstruction n := by
  classical
  intro G h4 capped bad
  obtain ⟨F, out⟩ := reduction_exists G h4 capped.2 bad
  have hBadF : GeneralLower.Bad F :=
    { free := out.target_free
      cap := by simpa [degreeCap] using out.target_cap
      safeCap := out.target_cap
      bad := out.target_bad }
  by_cases small : graphHighCount F ≤ highCountThreshold n - 8
  · exact lower.endpoint hBadF out.noSigning out.complete small
  have loBase : highCountThreshold n - 7 ≤ graphHighCount F := by omega
  have hge : highCountThreshold n ≤ graphHighCount F :=
    GeneralLower.lower33 (P := GeneralLower.defaultParams n)
      locData.density lower hBadF out.noSigning out.complete loBase
  have hlate : GeneralLocal28.Obligations n := local28.toObligations
  have hw : ∃ Q : SimpleGraph (Fin n), GeneralLower.Witness F Q :=
    Erdos151.GeneralLower.noncolourable_iff_witness.mp out.target_bad
  have hfloorShift : GeneralLower.OrderFloor F
      ((GeneralLower.defaultParams n).orderFloor + 1) :=
    GeneralLocal28.LateFloor.shift hlate.floor out.target_free out.target_cap
      out.noSigning out.complete out.target_bad hge
  have hfloorInd : GeneralLower.OrderFloor F
      (Erdos151.GeneralContactEstimates.individualWitnessFloor n) :=
    GeneralLocal28.LateFloor.individual hlate.floor out.target_free out.target_cap
      out.noSigning out.complete out.target_bad hge
  have hupper : graphHighCount F ≤ highCountThreshold n + 6 :=
    GeneralLocal28.lateUpper_of_individualFloor hfloorInd
      out.target_free out.target_cap hw
  have floorBase : GeneralLower.OrderFloor F
      (GeneralLower.defaultParams n).orderFloor := by
    intro Q w
    exact Nat.le_trans (Nat.le_succ _) (hfloorShift Q w)
  have hFacts : GeneralLower.Facts F (GeneralLower.defaultParams n) :=
    GeneralLower.facts locData.density hBadF floorBase
  obtain ⟨d⟩ := lower.completed out.target_free hBadF.cap out.complete
  let sd : GeneralLower.StageData (P := GeneralLower.defaultParams n) d.L :=
    GeneralLower.stageData (P := GeneralLower.defaultParams n)
      hFacts out.noSigning out.complete d.ret d.src
  exact dispatch lower sd hfloorShift hge hupper

/-- Alias mirroring the historical order-67 `Master.noObstruction`. -/
theorem noObstruction (n : ℕ)
    (locData : GeneralLocal.Local n)
    (lower : GeneralLower.Lower n)
    (local28 : GeneralLocal28.Local28 n) :
    NoObstruction n :=
  coreReduced n locData lower local28

/-- Connection to the corrected contact incidence layer: the stage data
produced by the core proof carries the cap-based contact estimate. -/
theorem core_stage_contact_estimate {n : ℕ} {P : GeneralLower.FactsParams n}
    {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : GeneralLower.Links G r}
    (sd : GeneralLower.StageData (P := P) L) (hn : 67 ≤ n) :
    (contactCoeffX n : ℤ) *
        (∑ v : Fin n, graphPureExcess G (GeneralLower.active G) v) +
      (contactCoeffD n : ℤ) *
        (∑ v : Fin n, graphContactDebtAt G (GeneralLower.active G) v) ≤
      (contactRhs n : ℤ) :=
  sd.contact_estimate hn

/-- Connection to the parametric allowance bound: the same stage data carries
the allowance inequality at every admissible deletion depth and debt. -/
theorem core_stage_allowance_bound {n : ℕ} {P : GeneralLower.FactsParams n}
    {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : GeneralLower.Links G r}
    (sd : GeneralLower.StageData (P := P) L) (hn : 67 ≤ n)
    (hC : 13 ≤ Erdos151.GeneralContactEstimates.safeSetCap n)
    {certifiedFloor : ℕ → ℕ → ℕ}
    (hfloor : Erdos151.GeneralAllowance.CertifiedFloor certifiedFloor)
    (k : ℕ) (g : ℤ)
    (hk : k ≤ Erdos151.GeneralAllowance.maxDeletionDepth n)
    (lo : 0 ≤ g) (hi : g ≤ Erdos151.GeneralAllowance.maxDebt n) :
    GeneralLower.AllowanceBound certifiedFloor n k g :=
  sd.allowance_estimate hn hC certifiedFloor hfloor k g hk lo hi

/-- Connection to the deletion-recurrence interface: a core high-count bound
is exactly the `HasHighCount` condition on a recurrence state. -/
theorem core_hasHighCount {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : highCountThreshold n ≤ graphHighCount G) (t e : ℕ) (D : ℤ) :
    GeneralRecurrence.HasHighCount n
      { t := t, e := e, D := D, highs := graphHighCount G } :=
  h

/-- Bundled deletion-recurrence bridge alongside the derived `NoObstruction`. -/
theorem coreReduced_with_recurrence (n : ℕ)
    (locData : GeneralLocal.Local n)
    (lower : GeneralLower.Lower n)
    (local28 : GeneralLocal28.Local28 n)
    (seq : ℕ → GeneralRecurrence.State n)
    (s₀ : GeneralRecurrence.State n)
    (h0 : seq 0 = s₀)
    (hstep : ∀ i,
      GeneralRecurrence.DeletionStep (seq i) (seq (i + 1)))
    (hpot : ∀ i, GeneralRecurrence.potential (seq (i + 1)) +
      GeneralRecurrence.dStep n ≤ GeneralRecurrence.potential (seq i))
    (base : GeneralRecurrence.SmallOrderBase n) :
    NoObstruction n ∧
      ∃ k ≤ s₀.t + 1,
        GeneralRecurrence.ColourableRemainder (seq k) :=
  ⟨coreReduced n locData lower local28,
    GeneralRecurrence.eventual_colourable_remainder n seq s₀ h0 hstep hpot base⟩

end Erdos151.GeneralNoObstruction
