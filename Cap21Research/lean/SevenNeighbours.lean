import DeletionEdges

/-! A live vertex has at least eight live marked neighbours. Its marked
    degree in the remaining part of the initial support can fall below
    seven only through edges missed by a deletion. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P A T : Finset (Fin n)} {x z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Marked edges to vertices still present in the initial support
    which have ceased to be live. -/
def missed (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : ℤ :=
  into (markedGraph G) (P ∩ activeSet G) x - into (markedGraph G) (liveSet G P) x

def sevenGap (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (y : Fin n) : ℤ :=
  max 0 (7 - into (markedGraph G) (P ∩ activeSet G) y)

private theorem gap_step (h4 : G.CliqueFree 4) (hx : Live G P x)
    (sub : A ⊆ P ∩ activeSet G) :
    (∑ y ∈ A, sevenGap G (P.erase x) y) - (∑ y ∈ A, sevenGap G P y) ≤ missed G P x := by
  have mem := live_in_active (G := G) (P := P) (mem_filter.mpr ⟨hx.mem,hx⟩)
  have row (y : Fin n) :
      sevenGap G (P.erase x) y - sevenGap G P y ≤
        if y ∈ liveSet G P then 0 else incidence (markedGraph G) x y := by
    have drop : into (markedGraph G) (P.erase x ∩ activeSet G) y +
        incidence (markedGraph G) x y = into (markedGraph G) (P ∩ activeSet G) y := by
      rw [show P.erase x ∩ activeSet G = (P ∩ activeSet G).erase x by ext; simp,
        show incidence (markedGraph G) x y = incidence (markedGraph G) y x by
          simp only [incidence,(markedGraph G).adj_comm (u := x) (v := y)]]
      exact sum_erase_add _ _ mem
    have bit : incidence (markedGraph G) x y = 0 ∨ incidence (markedGraph G) x y = 1 := by
      unfold incidence
      split <;> simp
    unfold sevenGap
    split
    · rename_i hy
      have := live_weight_nonneg h4 hy
      have := into_mono (markedGraph G) (live_in_active (G := G) (P := P)) y
      omega
    · omega
  rw [← sum_sub_distrib]
  refine (sum_le_sum fun y _ => row y).trans ?_
  have eq : (∑ y ∈ A, if y ∈ liveSet G P then 0 else incidence (markedGraph G) x y) =
      into (markedGraph G) (A \ liveSet G P) x := by
    simp [sum_ite,sdiff_eq_filter,into]
  rw [eq,missed,le_sub_iff_add_le]
  have add : into (markedGraph G) ((P ∩ activeSet G) \ liveSet G P) x +
      into (markedGraph G) (liveSet G P) x = into (markedGraph G) (P ∩ activeSet G) x :=
    sum_sdiff live_in_active
  rw [← add]
  exact add_le_add_left (into_mono _ (sdiff_subset_sdiff sub Subset.rfl) x) _

private theorem series_gap (h4 : G.CliqueFree 4) (s : Series C q β G T z D P k p)
    (sub : A ⊆ T.erase z ∩ activeSet G) :
    (∑ y ∈ A, sevenGap G (T.erase z) y) - (∑ y ∈ A, sevenGap G P y) ≤
      ∑ x ∈ P \ T.erase z, missed G (D x) x := by
  induction s with
  | stop hz _ _ eq =>
    rw [show T \ T.erase z = {z} by ext x; by_cases h : x = z <;> simp [h,hz.mem],
      sum_singleton,eq]
    exact gap_step h4 hz (sub.trans (inter_subset_inter (erase_subset ..) Subset.rfl))
  | @step R l x b hx _ eq next ih =>
    have chosen : x ∈ R \ T.erase z := mem_sdiff.mpr ⟨hx.mem,fun i =>
      (mem_erase.mp (next.last.1 (mem_erase.mp i).2)).1 rfl⟩
    rw [← add_sum_erase _ _ chosen,show (R \ T.erase z).erase x = R.erase x \ T.erase z by
      ext; simp; tauto,eq]
    have inc : T.erase z ⊆ R := (erase_subset ..).trans (next.last.1.trans (erase_subset ..))
    have := gap_step h4 hx (sub.trans (inter_subset_inter inc Subset.rfl))
    omega

/-- Each missing unit below seven at a survivor consumes a different
    marked contact that was unavailable to the live deletion. -/
theorem Series.sevenBound (s : Series C q β G T z D univ k p) (h4 : G.CliqueFree 4) :
    (∑ y ∈ T.erase z ∩ activeSet G, sevenGap G (T.erase z) y) ≤
      ∑ x ∈ univ \ T.erase z, missed G (D x) x := by
  have initial : (∑ y ∈ T.erase z ∩ activeSet G, sevenGap G univ y) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have live := (mem_inter.mp hy).2
    rw [← root_live] at live
    have d := live_weight_nonneg h4 live
    rw [root_live] at d
    rw [sevenGap,univ_inter]
    omega
  have h := series_gap h4 s (Subset.rfl (s := T.erase z ∩ activeSet G))
  rwa [initial,sub_zero] at h

theorem Series.sevenOfTight (s : Series C q β G T z D univ k p) (h4 : G.CliqueFree 4)
    (tight : (∑ x ∈ univ \ T.erase z, missed G (D x) x) = 0)
    {y : Fin n} (hy : y ∈ T.erase z ∩ activeSet G) :
    7 ≤ into (markedGraph G) (T.erase z ∩ activeSet G) y := by
  have le := single_le_sum (f := sevenGap G (T.erase z))
    (fun i _ => le_max_left _ _) hy
  have h := le.trans (s.sevenBound h4)
  rw [tight,sevenGap] at h
  omega

#print axioms Series.sevenBound
#print axioms Series.sevenOfTight
end
end Erdos151.Adaptive
