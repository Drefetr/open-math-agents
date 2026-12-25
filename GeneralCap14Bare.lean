import GeneralCap14Cuts

/-!
Direct lower bounds on bare incidences. The first bound uses only a
capped graph and one witness. The second uses the stronger
marked-degree dichotomy on a host admitting no partial signing.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y : Fin n}

theorem not_one (G : SimpleGraph (Fin n)) (v : Fin n) : graphMarkedDegree G v ≠ 1 := by
  intro one
  rw [← mark_univ,degTo] at one
  obtain ⟨x,e⟩ := card_eq_one.mp one
  have hx : x ∈ univ.filter ((markedGraph G).Adj v) := e.symm ▸ mem_singleton_self _
  obtain ⟨vx,y,yv,yx⟩ := (mem_filter.mp hx).2
  have hy : y ∈ univ.filter ((markedGraph G).Adj v) := mem_filter.mpr
    ⟨mem_univ _,yv.symm,x,vx.symm,yx.symm⟩
  rw [e] at hy
  exact yx.ne (mem_singleton.mp hy)

theorem checkRowAt {C : Nat} {ok : CutRow → Bool} (checked : everyRowAt C ok = true)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin n) :
    ok (cutRow G v) = true := by
  let m := graphMarkedDegree G v
  let b := bareDegree G v
  let a := bareInto G (activeSet G) v
  let q := degTo (markedGraph G) (activeSet G) v
  have h : m+b ≤ C := (split G v).trans_le (degree_cap h4 cap v)
  have ab : a ≤ b := (Nat.le.intro (degTo_compl (bare G) (activeSet G) v))
  have qm : q ≤ m := Nat.le.intro ((degTo_compl (markedGraph G) (activeSet G) v).trans
    (mark_univ G v))
  have line := List.all_eq_true.mp checked m (List.mem_range.mpr (by omega))
  rw [beq_eq_false_iff_ne.mpr (not_one G v),Bool.false_or] at line
  have cols := List.all_eq_true.mp line b (List.mem_range.mpr (by omega))
  have tabs := List.all_eq_true.mp cols a (List.mem_range.mpr (by omega))
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tabs q (List.mem_range.mpr (by omega)))
  change ok ⟨m,b,a,q,decide (active G v)⟩ = true
  by_cases hv : active G v
  · rw [decide_eq_true hv]
    exact (Bool.or_eq_true_iff.mp pair.2).resolve_left fun z =>
      (Nat.not_lt_of_le (eight_active h4 hv)) (of_decide_eq_true z)
  · rw [decide_eq_false hv]
    exact pair.1

theorem checkRow {ok : CutRow → Bool} (checked : everyRow ok = true)
    (h4 : G.CliqueFree 4) (cap : graphCap G 14) (v : Fin n) :
    ok (cutRow G v) = true :=
  checkRowAt checked h4 cap v

/-- Bare incidences from active vertices, including both orientations
of each bare edge inside the active set. -/
def B (G : SimpleGraph (Fin n)) : Int := ∑ v ∈ activeSet G, (bareDegree G v : Int)

def insideBare (G : SimpleGraph (Fin n)) : Int :=
  ∑ v ∈ activeSet G, (bareInto G (activeSet G) v : Int)

theorem sum_bareInc (G : SimpleGraph (Fin n)) : ∑ v, (cutRow G v).bareInc = B G := by
  simp only [CutRow.bareInc,cutRow,decide_eq_true_eq]
  exact sum_live G _

theorem sum_internal (G : SimpleGraph (Fin n)) : ∑ v, (cutRow G v).internal = insideBare G := by
  simp only [CutRow.internal,cutRow,decide_eq_true_eq]
  exact sum_live G _

theorem debt_eq_B (cap14 : safeSetCap n = 14) (G : SimpleGraph (Fin n)) :
    graphDebt G (active G) = 6*(supportSize G : Int)-B G := by
  unfold graphDebt graphContactDebtAt
  rw [sum_live,cap14,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change (supportSize G : Int) * (14-8) - B G = _
  ring

theorem active_reserve_85 (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) :
    3*exc Q + 4*((n : Int)-85)*supportSize G ≤ ∑ v, (cutRow G v).activeReserve 85 := by
  have per (x : CutRow) :
      x.activeReserve 85 = x.activeReserve n + 4*((n : Int)-85)*x.count := by
    unfold CutRow.activeReserve CutRow.activeCost CutRow.count
    split <;> ring
  simp only [per,sum_add_distrib,← mul_sum,count_live]
  exact add_le_add_left (active_reserve_sum h4 cap w) _

/-- This estimate also holds before eliminating signable links. -/
theorem active_bare_lower (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (w : Witness G Q) :
    (162+24*((n : Int)-85))*supportSize G + 37*exc (J G) + 18*exc Q +
      96*insideBare G ≤ 59*B G := by
  have test (v) := (of_decide_eq_true (checkRow incidenceTest_checked h4 cap v)).1
  have total := sum_le_sum (s := univ) fun v _ => test v
  simp only [sum_add_distrib,← mul_sum,markFlow_zero,bareFlow_zero,count_live,
    sum_bareInc,sum_internal,excess_live] at total
  linarith only [total,active_reserve_85 h4 cap w]

/-- Eliminating signable links strengthens the lower bound. -/
theorem active_bare_lower_reduced (h4 : G.CliqueFree 4) (cap : graphCap G 14)
    (stop : NoSigning G) (w : Witness G Q) :
    (40+4*((n : Int)-85))*supportSize G + 4*exc (J G) + 3*exc Q +
      16*insideBare G ≤ 12*B G := by
  have test (v) := (of_decide_eq_true (checkRow incidenceTest_checked h4 cap v)).2
    (marked_or_five h4 stop v)
  have total := sum_le_sum (s := univ) fun v _ => test v
  simp only [sum_add_distrib,← mul_sum,markFlow_zero,bareFlow_zero,count_live,
    sum_bareInc,sum_internal,excess_live] at total
  linarith only [total,active_reserve_85 h4 cap w]

end
end Erdos151.GeneralLower.PaidDeletion.DirectBand
