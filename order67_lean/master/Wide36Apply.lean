import order67_lean.master.FrontExclude36
import order67_lean.master.Wide36Check

/-! Reduce the large cut to three profiles of the mixed high
vertices, or a single exposed low and no mixed high. -/
namespace Erdos151.Order67.Master.Wide36
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {ia m : Nat}

structure Cover (ia m : Nat) : Prop where
  bottom : Band ia m 0 1360
  lower : Band ia m 1360 1370
  upper : Band ia m 1370 1380
  top : Band ia m 1380 1464

theorem Cover.exclude (ok : Cover ia m) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (p : Data G ia m) : False := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have useWidth := @contradiction G ia m l f stop done p pr.pure
  by_cases a : Selection.width G ≤ 1360
  · exact useWidth p.bottom a ok.bottom
  by_cases b : Selection.width G ≤ 1370
  · exact useWidth (by omega) b ok.lower
  by_cases c : Selection.width G ≤ 1380
  · exact useWidth (by omega) c ok.upper
  exact useWidth (by omega) p.top ok.top

theorem single_pure (f : Facts G) (done : Complete G) (h : Reduction.highCount G = 36)
    (sz : supportSize G = 30) (ex : count (exposed G) = 1) : Small35.Pure G := by
  intro v highV
  apply Classical.byContradiction
  intro mixedV
  have hit : exposed G v :=
    ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) highV,
      (support_core G v).mp mixedV⟩
  have extra : count (Selection.inactive G) + count (fun u => u = v) ≤ count (exposed G) := by
    refine count_disjoint_le ?_ (fun _ e => e.symm ▸ hit) (fun _ i e => i.2 (e.symm ▸ highV))
    intro u i
    exact ⟨i.1,(support_core G u).mp (positive f.free f.cap done u i.2)⟩
  rw [count_singleton] at extra
  have := Across.inactive_count f.free f.cap
  omega

theorem apply_cover (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 36)
    (floor : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 32) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G) (lo : 22 ≤ exc (J G))
    (c02 : Cover 0 2) (c11 : Cover 1 1) (c12 : Cover 1 2) :
    supportSize G = 30 ∧ Small35.Pure G := by
  have rem := residual_many36 a l f stop done eq floor hi db many
  rcases rem with ⟨small,_⟩|⟨level,h⟩
  · omega
  rcases h with ⟨sz,lower,upper,d⟩|⟨sz,n,d⟩
  · by_cases b : count (exposed G) = 1
    · exact ⟨sz,single_pure f done eq sz b⟩
    exfalso
    by_cases c : count (exposed G) = 2
    · exact c11.exclude l f stop done
        (geometry f stop done eq (by omega) c (by decide) level many d)
    exact c12.exclude l f stop done
      (geometry f stop done eq (by omega) (by omega) (by decide) level many d)
  exact (c02.exclude l f stop done
    (geometry f stop done eq (by omega) n (by decide) level many (by omega))).elim

end Erdos151.Order67.Master.Wide36
