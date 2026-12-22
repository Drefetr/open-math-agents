import order67_lean.master.ExcessDebt34
import order67_lean.master.DebtWindow34

/-! Enter the zero-crossing part of the H34 trial table at the graph's
own debt and pure excess. No initial mask membership is assumed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

set_option maxHeartbeats 3000000 in
private theorem in_trial {e d : Int} {x : Nat} (lev : e = 18 ∨ e = 20)
    (ed : e ≤ d) (de : d ≤ 21) (lo : 89 ≤ x)
    (hi : 26 * (x : Int) + 17 * d ≤ 2856) :
    (⟨e,0,d,x⟩ : Prices34.Point) ∈ Prices34.points := by
  have checked : ([18,20] : List Int).all (fun a =>
      (List.range 4).all (fun b => (List.range 10).all (fun c =>
        decide (a ≤ 18+(b:Int) → 26*(89+(c:Int)) + 17*(18+(b:Int)) ≤ 2856 →
          (⟨a,0,18+(b:Int),89+c⟩ : Prices34.Point) ∈ Prices34.points)))) = true :=
    by decide +kernel
  have h := List.all_eq_true.mp checked e (by rcases lev with rfl|rfl <;> simp)
  have t := List.all_eq_true.mp h (d-18).toNat (List.mem_range.mpr (by omega))
  have test := of_decide_eq_true (List.all_eq_true.mp t (x-89) (List.mem_range.mpr (by omega)))
  rw [show 18+((d-18).toNat : Int) = d by omega,show 89+(x-89) = x by omega] at test
  exact test ed (by omega)

theorem pure_trial (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (c : crossing G = 0)
    (hi : exc (J G) ≤ 22) : cell G ∈ Prices34.points ∧ debt G ≤ 21 ∧
    Spend34.Sloped.remaining (exc (J G)) (Selection.width G) := by
  obtain ⟨d,win⟩ := Spend34.debt_window a l f stop done h c hi
  refine ⟨?_,d,win⟩
  have p := Spend34.exterior_of_zero f stop done h c
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  unfold Spend34.Sloped.remaining at win
  have bound := Spend34.excess_debt f stop done h p pr.pure (Spend34.root a l f p hi) (by omega)
  have := ambient_width G
  have := marked_cut_size f.free stop (by omega)
  have := mixed_budget f.free f.cap stop (by omega)
  have := debt_identity G
  have := crossing_identity f.free
  have := internal_le_debt f.free f.cap
  have := p.size
  unfold cell
  rw [c]
  exact in_trial (by omega) (by omega) (by omega) (by omega) bound

end Erdos151.Order67.Master
