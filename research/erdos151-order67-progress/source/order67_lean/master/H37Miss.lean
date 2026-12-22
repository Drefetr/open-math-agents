import order67_lean.master.H37Diameter
import order67_lean.master.Conflict37

/-! Zeros and singles whose sole bare contact is at a low anchor
are disjoint classes of outsiders missing all pure anchors. -/
namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private anchor from order67_lean.master.PureTwelve
variable {G : Host}

theorem miss (f : Facts G) (p : Spend37.Exterior G) (done : Complete G) (x : V)
    (h : high G x) :
    2*((noContact G x:Int)+Conflict37.j G x) ≤
      (Selection.r G x:Int)*(27-2*(degree G x:Int)+Selection.r G x) := by
  have bare {y z : V} (a : pureAnchors G x y) (e : G.adj y z) : Reduction.Bare G y z := by
    have off : ¬ active G y := by
      intro hz
      exact Nat.not_le_of_gt (Nat.lt_succ_of_le (WitnessCore.active_low f.free f.cap hz)) a.2
    exact anchor (p.pure y off) e
  have both : noContact G x + Conflict37.j G x ≤ count (missed G x (pureAnchors G x)) := by
    apply count_disjoint_le
    · intro u z
      exact ⟨z.1,z.2.1,fun y a e => z.2.2 ⟨y,a.1,bare a e⟩⟩
    · rintro u ⟨⟨z,b⟩,y,xy,lo,uy⟩
      refine ⟨z.1.1,z.1.2,?_⟩
      intro i a iu
      have n : y ≠ i := fun e => lo (e.symm ▸ a.2)
      have t : count (fun z => z = y) + count (fun z => z = i) ≤ Pay.B G x u :=
        count_disjoint_le (fun _ s => s.symm ▸ And.intro xy.1 uy)
          (fun _ s => s.symm ▸ And.intro a.1.1 ((Selection.bareNet G).symm (bare a iu)))
          (fun _ e q => n (e.symm.trans q))
      rw [count_singleton,count_singleton,b] at t
      omega
    rintro u z ⟨_,y,xy,_,uy⟩
    exact z.2.2 ⟨y,xy,(Selection.bareNet G).symm uy⟩
  have := diameterMissing f p done x h
  omega

end Erdos151.Order67.Master.H37
