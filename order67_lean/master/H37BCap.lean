import order67_lean.master.H37BCheck
import order67_lean.master.Exterior37

/-! The pure deletion estimates are available on all positive rows
at both excesses. Only the zero row may need a further deletion. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices Lower33 Spend37 Spend37.Sloped
variable {G : Host}

theorem width1742 (f : Facts G) : Selection.width G ≤ 1742 := by
  have all : Exterior41.total (fun _ => (26:Int)) = 1742 := by
    simpa [keep,count_all] using total_keep (fun _ => True) 26
  rw [← all]
  apply Exterior41.total_le
  intro v
  have := degree_le f.free f.cap v
  have := degree_split G v
  omega

theorem bcap (a : Local) (l : Lower) (f : Facts G) (p : Spend37.Exterior G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    {e cap : Int} (eq : exc (J G) = e) (hi : e ≤ 28)
    (price : ∀ w : Int, 0 ≤ w → w ≤ 1742 →
      ∃ low high, low ≤ w ∧ w ≤ high ∧ BarePrice.Accepts e cap low high 1 1)
    (even : cap % 2 = 0) : B G ≤ cap-2 := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have can := hit37 (hit := 1) a f p fl (by omega) (by omega) (by decide)
  have span := short37 (miss := 1) a f p fl (by omega) (by omega) (by decide)
  have root : RootAt G 1 1 := rootAt l f p can span (by decide)
  have slope := plain l f done p can
  obtain ⟨lo,w,start,finish,ok⟩ := price (Selection.width G) (Selection.width_even G).1 (width1742 f)
  have := evenB G
  by_contra too
  exact BarePrice.exclude f stop done h p src.pure root slope eq (by omega) start finish ok

end Erdos151.Order67.Master.Conflict37
