import order67_lean.master.DebtWidth34
import order67_lean.master.Debt34W1366
import order67_lean.master.Debt34W1370
import order67_lean.master.Debt34W1372
import order67_lean.master.SlopeChecks34

/-! Apply the two families of comparison certificates directly to the graph.
The excess, debt and width arguments do not use membership in Trial. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
open private ranges from order67_lean.master.SpendWindow34
variable {G : Host}

private theorem narrow {e w : Int} (range : remaining e w)
    (cut : ∀ {t i : Int}, Sloped.Accepts t i i → e = t → w ≠ i) :
    Sloped.remaining e w := by
  obtain ⟨residue,lev⟩ := range
  refine ⟨residue,?_⟩
  rcases lev with ⟨eq,_,_⟩ | ⟨eq,_,_⟩ | ⟨eq,_,_⟩
  · have := cut Sloped.check18_1354 eq
    have := cut Sloped.check18_1358 eq
    have := cut Sloped.check18_1362 eq
    omega
  · have := cut Sloped.check20_1360 eq
    have := cut Sloped.check20_1364 eq
    have := cut Sloped.check20_1368 eq
    omega
  · have := cut Sloped.check22_1366 eq
    have := cut Sloped.check22_1370 eq
    have := cut Sloped.check22_1374 eq
    omega

private theorem band {e d w : Int} (lo : 18 ≤ e) (hi : e ≤ 22) (de : e ≤ d)
    (even : e % 2 = 0) (price : 29*(w-e)+96*d ≤ 41346) : levels e e w := by
  unfold levels
  omega

theorem debt_range (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34)
    (p : Exterior G) (hi : exc (J G) ≤ 22) :
    Sloped.remaining (exc (J G)) (Selection.width G) := by
  have lb := debt_floor a l f stop done h p hi
  have ub := debt_ceiling a l f stop done h p hi
  have lev := band f.bottom hi (internal_le_debt f.free f.cap) f.even ub
  have paid := root a l f p hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have residue : (Selection.width G - exc (J G)) % 4 = 0 := by
    have := ambient_width G
    have := p.noCross
    have := p.size
    have := marked_cut_size f.free stop (by omega)
    have := twice_edges G
    have := twice_edges (marked G)
    omega
  have cut {e i j : Int} (cert : Accepts e false i j) (level : exc (J G) = e) :
      Selection.width G < i ∨ j < Selection.width G := by
    apply Classical.byContradiction
    intro no
    exact exclude f stop done h p src.pure e level false paid (lo := i) (hi := j) (by omega) (by omega) cert
  apply narrow (ranges lev lb (Int.le_refl _) residue cut)
  intro e w cert level eq
  exact Sloped.exclude f stop done h p src.pure paid (slope l f done p hi) level
    (Int.le_of_eq eq.symm) (Int.le_of_eq eq) cert

/-- The three further charges suffice at every debt of at least 22. -/
theorem debt_window (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34)
    (c : crossing G = 0) (hi : exc (J G) ≤ 22) :
    debt G ≤ 21 ∧ Sloped.remaining (exc (J G)) (Selection.width G) := by
  have p := exterior_of_zero f stop done h c
  have range := debt_range a l f stop done h p hi
  refine ⟨?_,range⟩
  have ub := debt_ceiling a l f stop done h p hi
  have paid := root a l f p hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  apply Int.le_of_not_gt
  intro big
  unfold Sloped.remaining at range
  have cp := debt_balance f stop done h p src.pure paid (u := 1372) (by omega) pay1372
  have bp := debt_balance f stop done h p src.pure paid (u := 1370) (by omega) pay1370
  have ap := debt_balance f stop done h p src.pure paid (u := 1366) (by omega) pay1366
  omega

end Erdos151.Order67.Master.Spend34
