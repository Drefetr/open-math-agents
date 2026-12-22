import order67_lean.master.DebtWindow34
import order67_lean.master.DebtSlopeCheck
import order67_lean.master.DebtSlope1366
import order67_lean.master.DebtSlope1370
import order67_lean.master.DebtSlope1374
import order67_lean.master.DebtSlope1372
import order67_lean.master.DebtSlope1376

/-! The debt and the second-deletion charges on the same vertex rows. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

private theorem final_debt {e d w : Int}
    (range : Sloped.remaining e w) (le : e ≤ d)
    (cap : 29*(w-e)+96*d ≤ 41346)
    (cut : ∀ {t i q : Int}, Sloped.AtDebt t i q → e = t → w = i → d < q) :
    d ≤ 20 ∧ (w = 1366 → d ≤ 19) := by
  have a := cut Sloped.charge1366
  have b := cut Sloped.charge1370
  have c := cut Sloped.charge1374
  have u := cut Sloped.charge1372
  have v := cut Sloped.charge1376
  unfold Sloped.remaining at range
  omega

theorem debt_twenty (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34)
    (c : crossing G = 0) (hi : exc (J G) ≤ 22) :
    debt G ≤ 20 ∧ (Selection.width G = 1366 → debt G ≤ 19) ∧
      Sloped.remaining (exc (J G)) (Selection.width G) := by
  have p := exterior_of_zero f stop done h c
  have range := debt_range a l f stop done h p hi
  have ub := debt_ceiling a l f stop done h p hi
  have paid := root a l f p hi
  have bound : Sloped.Bound G := slope l f done p hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have cut {e w d : Int} (cert : Sloped.AtDebt e w d) (level : exc (J G) = e)
      (eq : Selection.width G = w) : debt G < d := by
    exact Int.lt_of_not_ge (fun hd =>
      Sloped.excludeAtDebt f stop done h p src.pure paid bound level eq hd cert)
  have bounds := final_debt range (internal_le_debt f.free f.cap) ub cut
  exact ⟨bounds.1,bounds.2,range⟩

end Erdos151.Order67.Master.Spend34
