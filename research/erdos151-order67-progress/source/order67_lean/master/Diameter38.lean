import order67_lean.master.H37Miss
import order67_lean.master.H37Anchors
import order67_lean.master.BusyLinkMass35
import order67_lean.master.Spend38
import order67_lean.master.PureTwelve

/-! Extend a set of independent anchors by one position at a time.
The outsiders that first meet an added anchor form a safe subset of
its neighbourhood. They can be adjoined to all the earlier anchors. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction LowerPrices Lower33
open Exterior41 hiding combine
open scoped Classical
open private anchor from order67_lean.master.PureTwelve
variable {G : Host} {x : V}

open H37 (missed pureAnchors)
open private reach from order67_lean.master.H37Diameter
private theorem pureHigh (f : Facts G) (p : Spend38.Exterior G) (h : high G x) :
    degree G x = Reduction.bareDegree G x := by
  apply p.pure
  intro a
  have := WitnessCore.active_low f.free f.cap a
  unfold high at h
  omega

theorem diameterMissing (f : Facts G) (p : Spend38.Exterior G) (done : Complete G) (x : V)
    (h : high G x) :
    2 * (count (missed G x (pureAnchors G x)):Int) ≤
      (Selection.r G x:Int)*(27-2*(degree G x:Int)+Selection.r G x) := by
  have pure := pureHigh f p h
  apply reach f done pure (fun _ a => a.1.1)
  apply Nat.le_antisymm
  · apply count_disjoint_le (fun _ a => a.1.1) (fun _ a => a.2.1)
    intro y b c
    have := WitnessCore.active_low f.free f.cap c.1
    exact Nat.not_le_of_gt (Nat.lt_succ_of_le this) b.2
  apply count_cover_le
  intro y e
  have q := anchor pure e
  by_cases a : active G y
  · exact .inr ⟨a,q⟩
  have highY : high G y := by
    unfold high
    rw [← p.pure y a]
    exact degree_ge f.free f.cap done y
  exact .inl ⟨q,highY⟩

theorem diameter (f : Facts G) (p : Spend38.Exterior G) (done : Complete G) (x : V)
    (h : high G x) :
    2*((supportSize G:Int)-(Selection.r G x:Int)) ≤
      (Selection.r G x:Int)*(27-2*(degree G x:Int)+Selection.r G x) +
      2*neighbours (Selection.bareNet G) (fun y => keep (high G y) (Selection.r G y:Int)) x := by
  let A := pureAnchors G x
  let S : Set67 := fun z => active G z ∧ ¬ G.adj x z
  have sz : supportSize G ≤ count S + Selection.r G x := by
    apply count_cover_le
    intro z hz
    by_cases e : G.adj x z
    · exact .inr ⟨hz,anchor (pureHigh f p h) e⟩
    exact .inl ⟨hz,e⟩
  have eq : neighbours (Selection.bareNet G) (fun y => keep (high G y) (Selection.r G y:Int)) x =
      mass (Selection.bareNet G) (active G) A := by
    rw [mass_symm]
    apply total_congr
    intro y
    by_cases e : Reduction.Bare G x y <;> simp [A,pureAnchors,keep,Selection.r,Selection.bareNet,e]
  rw [eq]
  have cover : (count S:Int) ≤ (count (missed G x A):Int) + mass (Selection.bareNet G) (active G) A := by
    rw [← indicator,← indicator]
    unfold mass
    rw [← total_add]
    apply Exterior41.total_le
    intro z
    by_cases zs : S z
    · have za := zs.1
      by_cases m : missed G x A z
      · simp [keep,zs,m,za]
      have vis : ∃ y, A y ∧ G.adj y z := by
        apply Classical.byContradiction
        intro nv
        have ne : z ≠ x := by
          intro t
          have := WitnessCore.active_low f.free f.cap (show active G x from t ▸ za)
          unfold high at h
          omega
        exact m ⟨ne,zs.2,fun y hy yz => nv ⟨y,hy,yz⟩⟩
      obtain ⟨y,ay,yz⟩ := vis
      have := Busy35.first_hit (G := Selection.bareNet G) ay
        ((Selection.bareNet G).symm (anchor (pureHigh f p ay.2) yz))
      simp only [keep,if_pos zs,if_neg m,if_pos za]
      omega
    simp only [keep,if_neg zs]
    split <;> split <;> omega
  have := diameterMissing f p done x h
  unfold A at cover ⊢
  omega

end Erdos151.Order67.Master.Spend38



/-! Zeros and singles whose sole bare contact is at a low anchor
are disjoint classes of outsiders missing all pure anchors. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 LowerPrices Lower33
open H37 (missed pureAnchors)
open scoped Classical
open private anchor from order67_lean.master.PureTwelve
variable {G : Host}

theorem miss (f : Facts G) (p : Spend38.Exterior G) (done : Complete G) (x : V)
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

end Erdos151.Order67.Master.Spend38



/-! A triangle of uncovered outsiders forces three different active
anchors. Equality of two of the anchors would give a four-clique. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open private triple zero_pair zero_adj from order67_lean.master.PureTwelve
open private three_of from order67_lean.master.BusyNonusers35
open private anchor from order67_lean.master.PureTwelve
variable {G : Host}

theorem anchorThree (f : Facts G) (p : Spend38.Exterior G) (x : V)
    (d : Reduction.bareDegree G x = 12) (z : noContact G x = 3) : 3 ≤ Selection.r G x := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := triple (S := zeros G x) (Nat.le_of_eq z.symm)
  have tri : Reduction.Tri G a b c :=
    ⟨zero_adj f.cap d ha hb ab,zero_adj f.cap d hb hc bc,zero_adj f.cap d hc ha ac.symm⟩
  obtain ⟨_,i,hi,ia,ib⟩ := zero_pair f.cap d ha hb ab (fun e => e.2 tri.mark.2)
  obtain ⟨_,j,hj,jb,jc⟩ := zero_pair f.cap d hb hc bc (fun e => e.2 tri.rotate.mark.2)
  obtain ⟨_,k,hk,kc,ka⟩ := zero_pair f.cap d hc ha ac.symm (fun e => e.2 tri.rotate.rotate.mark.2)
  have live (u y : V) (h : zeros G x u) (e : Reduction.Bare G x y) (yu : G.adj y u) :
      active G y := Classical.byContradiction fun n => h.2.2 ⟨y,e,anchor (p.pure y n) yu⟩
  exact three_of (a := i) (b := j) (c := k) ⟨live a i ha hi ia,hi⟩
    ⟨live b j hb hj jb,hj⟩ ⟨live c k hc hk kc,hk⟩
    (fun eq => f.free i a b c ia ib (eq.symm ▸ jc) tri)
    (fun eq => f.free i a b c ia ib (eq.symm ▸ kc) tri)
    (fun eq => f.free j a b c (eq.symm ▸ ka) jb jc tri)

end Erdos151.Order67.Master.Spend38
