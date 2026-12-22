import order67_lean.selection32.BipConflict
import order67_lean.selection32.OddConflict
import order67_lean.selection32.Restrict

/-! One crossing budget for both complementary-colour modes, valid for
every rechoice of the active colours. -/
namespace Erdos151.Order67.Selection32.Conflict
open Reduction Exterior41

variable {G : Host} {d : Labels (Cross G)} {c : Triple}

theorem stable_budget (k : K4Free G) (cap : Cap G) (seven : count d.L ≤ 7)
    (adm : Admissible G (outside G) c) (need : Needed G (outside G) c) :
    ∃ w, Budget d w ∧ Stable d c w := by
  by_cases bip : Link.Bip (outer d) d.L
  · refine ⟨fun _ _ => 1,?_,?_⟩
    · unfold Budget
      rw [total_keep,Int.mul_comm]
      exact Int.le_refl _
    · intro a sym
      have h (i : Fin 3) := bip_pair k seven bip a (c i) sym
      let p := fun i => Classical.choose (h i)
      refine ⟨p,fun i j => !p i j, fun i => (Classical.choose_spec (h i)).1,
        fun i => (Classical.choose_spec (h i)).2,?_⟩
      intro i j _
      cases e : p i j <;> simp [e]
  · exact odd_pair k cap seven bip adm need

end Erdos151.Order67.Selection32.Conflict
