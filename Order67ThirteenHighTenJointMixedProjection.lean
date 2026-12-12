import Order67ThirteenHighTenJointProjection
import Order67ThirteenHighTenJointMixedWindow

/-! Transfer mixed-window quantities to the labelled bare high graph. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
variable {F : SimpleGraph (Fin 13)} {e : Fin 13 ↪ Fin 67}

def mixedEligibleLabels (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (S : Finset (Fin 13))
    (i : Fin 13) (lo hi : Fin 13 → ℕ) (d : Fin 13 → ℕ → ℕ) : Finset (Fin 13) :=
  S.filter (fun y => ¬ F.Adj i y ∧
    (Finset.univ.filter (fun z => F.Adj i z ∧ F.Adj y z)).card = 0 ∧
    ((Icc (lo y) (hi y)).filter (fun b => b + 2 ≤ d y b)).card ≠ 0)

theorem labeled_mixed_eligible_extras [DecidableRel F.Adj] (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13)
    (lo hi : Fin 67 → ℕ) (d : Fin 67 → ℕ → ℕ) :
    (mixedEligibleLabels F (selectedLabels e J) i (lo ∘ e) (hi ∘ e) (d ∘ e)).map e =
      impureEligibleExtras G H J (e i) lo hi d := by
  let S := selectedLabels e J
  let W := S.filter (fun y => ¬ F.Adj i y ∧ ∀ z, F.Adj i z → ¬ F.Adj y z)
  let U := eligibleHighExtras G H J (e i)
  have hW : W.map e = U := labeled_eligible_extras hImage hAdj i
  have hZero (y : Fin 13) : (Finset.univ.filter (fun z => F.Adj i z ∧ F.Adj y z)).card = 0 ↔
      ∀ z, F.Adj i z → ¬ F.Adj y z := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp only [mem_filter,mem_univ,true_and]
    tauto
  have hExists (y : Fin 13) : ((Icc (lo (e y)) (hi (e y))).filter (fun b => b + 2 ≤ d (e y) b)).card ≠ 0 ↔
      ∃ b ∈ Icc (lo (e y)) (hi (e y)), b + 2 ≤ d (e y) b := by
    rw [← Nat.pos_iff_ne_zero, card_pos]
    simp only [Finset.Nonempty,mem_filter]
  have hFin : mixedEligibleLabels F S i (lo ∘ e) (hi ∘ e) (d ∘ e) =
      W.filter (fun y => ∃ b ∈ Icc (lo (e y)) (hi (e y)), b + 2 ≤ d (e y) b) := by
    ext y
    simp only [mixedEligibleLabels,Function.comp_apply,W,mem_filter,hZero,hExists]
    tauto
  change W.map e = eligibleHighExtras G H J (e i) at hW
  rw [hFin,impureEligibleExtras,← hW,filter_map]
  apply congrArg (Finset.map e)
  ext y
  simp only [mem_filter,Function.comp_apply]

#print axioms labeled_mixed_eligible_extras
end Erdos151.Order67.RankTenJoint
