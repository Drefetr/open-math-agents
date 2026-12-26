import SevenNeighbours
import TrialInterface

/-! Turn the seven-neighbour bound into integer inequalities on trial
    rows and tagged pairs. The only graph hypothesis is K₄-freeness. -/
namespace Erdos151.Adaptive.Trial
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical

/-- Shortfall after counting only the bare neighbours outside the support. -/
def outsideGap (x : CutRow) (d : ℤ) : ℤ := max 0 (7 + (x.r : ℤ) + 2*x.h - d)

/-- Shortfall if all the original bare neighbours had survived. -/
def bareGap (x : CutRow) (d : ℤ) : ℤ := max 0 (7 + (x.r : ℤ) + 2*x.b - d)

def roundedGap (x : CutRow) (d : ℤ) : ℤ := (bareGap x d + 1) / 2

structure SevenTotals where
  slack2 : ℤ
  crossing : ℤ
  outside : ℤ
  bare : ℤ
  rounded : ℤ
  deriving DecidableEq

def sevenTotals (e : EdgeTotals) (sum : (CutRow → ℤ → ℤ) → ℤ) : SevenTotals :=
  ⟨e.availableTwice - 2*e.required, e.bareCross, sum outsideGap, sum bareGap, sum roundedGap⟩

/-- Each missed marked edge covers at most one unit of deficit. A bare
    crossing covers at most two, both at the same survivor. -/
def SevenTotals.Fits (a : SevenTotals) : Prop :=
  2*a.outside ≤ a.slack2 ∧ 2*a.bare ≤ a.slack2 + 4*a.crossing ∧
  2*a.rounded ≤ a.slack2 + 2*a.crossing

instance (a : SevenTotals) : Decidable a.Fits := by unfold SevenTotals.Fits; infer_instance

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {T : Finset (Fin n)} {z : Fin n} {D : Fin n → Finset (Fin n)}

def seven (t : Trial n) : SevenTotals :=
  sevenTotals t.edges (fun f => ∑ y ∈ t.tagged,
    f (t.row y) ((t.degree false y : ℤ) + t.degree true y))

theorem sevenOfEquality {t : Trial n} (h : t.seven.Fits) (eq : t.seven.slack2 = 0)
    {y : Fin n} (hy : y ∈ t.tagged) :
    7 + ((t.row y).r : ℤ) + 2*(t.row y).h ≤ (t.degree false y : ℤ) + t.degree true y := by
  have lo := h.1
  rw [eq] at lo
  have one := single_le_sum (f := fun i => outsideGap (t.row i)
    ((t.degree false i : ℤ) + t.degree true i)) (fun _ _ => le_max_left _ _) hy
  change _ ≤ t.seven.outside at one
  unfold outsideGap at one
  omega

noncomputable section

private theorem deleted (d : Bool → Fin n → ℕ) :
    insert (record G T z D d).last (record G T z D d).pre = univ \ T.erase z := by
  ext x
  simp [record]
  tauto

/-- Twice the slack of the previous cut counts every missed contact twice. -/
theorem slack_record (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (record G T z D (fun i => graphDegree (side (untrimmed good) i))).seven.slack2 =
      2 * ∑ x ∈ univ \ T.erase z, missed G (D x) x := by
  simp only [seven,sevenTotals,EdgeTotals.availableTwice,lost_record s good]
  have row (x) : ((cutRow G x).q : ℤ) = into (markedGraph G) (activeSet G) x := by
    rw [into_card]; rfl
  unfold edges edgeTotals
  rw [deleted]
  simp only [record,row,extraAt,missed,add_sub_cancel]
  rw [← s.activeEdges,← Finset.mul_sum,sum_sub_distrib]
  ring

theorem crossing_record (s : Series C q β G T z D univ k p) (d : Bool → Fin n → ℕ) :
    (record G T z D d).seven.crossing =
      ∑ y ∈ T.erase z ∩ activeSet G, into (bare G) (univ \ T.erase z) y := by
  simp only [seven,sevenTotals,edges,edgeTotals,deleted]
  exact s.bareCrossing

private theorem pair_bounds (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (y : Fin n) (hy : y ∈ T.erase z ∩ activeSet G) :
    let d := (graphDegree (side (untrimmed good) false) y : ℤ) +
      graphDegree (side (untrimmed good) true) y
    let g := sevenGap G (T.erase z) y
    let b := into (bare G) (univ \ T.erase z) y
    outsideGap (cutRow G y) d ≤ g ∧ bareGap (cutRow G y) d ≤ g + 2*b ∧
      roundedGap (cutRow G y) d ≤ g + b := by
  have pair := sides_active_load (singleton_subset_iff.mpr (mem_inter.mp hy).1) (untrimmed good)
  simp only [loadOn,sum_singleton,weighted] at pair
  have lower := into_mono (bare G) s.inactiveRemain y
  have split : into (markedGraph G) (T.erase z ∩ activeSet G) y +
      into (markedGraph G) (activeSet G)ᶜ y = into (markedGraph G) (T.erase z) y := by
    rw [show T.erase z ∩ activeSet G = T.erase z \ (activeSet G)ᶜ by ext; simp]
    exact sum_sdiff s.inactiveRemain
  have total : into (bare G) (univ \ T.erase z) y + into (bare G) (T.erase z) y =
      into (bare G) univ y := sum_sdiff (subset_univ _)
  have hr : ((cutRow G y).r : ℤ) = into (markedGraph G) (activeSet G)ᶜ y := by
    rw [row_r,into_card]; rfl
  have hh : ((cutRow G y).h : ℤ) = into (bare G) (activeSet G)ᶜ y := by
    rw [row_h,into_card]; rfl
  have hb : ((cutRow G y).b : ℤ) = into (bare G) univ y := by rw [into_card]; rfl
  have := into_nonneg (bare G) (univ \ T.erase z) y
  simp only [outsideGap,roundedGap,bareGap,sevenGap,hr,hh,hb]
  omega

theorem seven_record (h4 : G.CliqueFree 4) (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    (record G T z D (fun i => graphDegree (side (untrimmed good) i))).seven.Fits := by
  have low := sum_le_sum fun y hy => (pair_bounds s good y hy).1
  have full := sum_le_sum fun y hy => (pair_bounds s good y hy).2.1
  have ceil := sum_le_sum fun y hy => (pair_bounds s good y hy).2.2
  rw [sum_add_distrib,← Finset.mul_sum] at full
  rw [sum_add_distrib] at ceil
  have := s.sevenBound h4
  rw [SevenTotals.Fits,slack_record s good,crossing_record s]
  simp only [seven,sevenTotals,tagged_record]
  dsimp only [record]
  omega

theorem seven_marked_record (h4 : G.CliqueFree 4) (s : Series C q β G T z D univ k p) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (eq : (record G T z D (fun i => graphDegree (side (untrimmed good) i))).seven.slack2 = 0)
    {y : Fin n} (hy : y ∈ T.erase z ∩ activeSet G) :
    7 ≤ into (markedGraph G) (T.erase z ∩ activeSet G) y := by
  rw [slack_record s good] at eq
  exact s.sevenOfTight h4 (by omega) hy

/-- The new cut needs K₄-freeness. Retain the original, more general
    trial contract and supply the extra bound on the same graph record. -/
def SolvesSeven (M : PriceCheck.Model)
    (pass : Trial M.n → ℕ → ℕ → ℤ → Prop) : Prop :=
  ∀ s k, M.q+k ≤ s → s ≤ M.n → ∀ t : Trial M.n, t.Ready s k → t.seven.Fits →
    ∀ m, M.lo ≤ m → m ≤ M.hi → pass t s k m

theorem reduceSeven {M : PriceCheck.Model} {H : SimpleGraph (Fin M.n)}
    {F : Finset (Fin M.n)} {a U : ℤ} {pass : Trial M.n → ℕ → ℕ → ℤ → Prop}
    (h4 : H.CliqueFree 4) (cover : SolvesSeven M pass)
    (L : Ledger M.C M.q M.beta H F k p a U) (size : M.q+k ≤ supportSize H)
    (finish : ∀ T z D, F = T.erase z → Series M.C M.q M.beta H T z D univ k p →
      ∀ c (good : GoodColouring (restrict (markedGraph H) (T.erase z)) c),
        (∀ m, M.lo ≤ m → m ≤ M.hi →
          pass (record H T z D (fun i => graphDegree (side (untrimmed good) i))) (supportSize H) k m) →
        False) : False := by
  refine reduce (M := M) (pass := fun t s k m => t.seven.Fits → pass t s k m)
    (fun s k lo hi t r m l u fit => cover s k lo hi t r fit m l u) L size ?_
  intro T z D eq s c good results
  exact finish T z D eq s c good (fun m l u => results m l u (seven_record h4 s good))

#print axioms sevenOfEquality
#print axioms slack_record
#print axioms crossing_record
#print axioms seven_record
#print axioms seven_marked_record
#print axioms reduceSeven
end
end Erdos151.Adaptive.Trial
