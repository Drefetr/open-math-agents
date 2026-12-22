import order67_lean.master.Spend37
import order67_lean.master.BusyNonusers35

/-! A triangle of uncovered outsiders forces three different active
anchors. Equality of two of the anchors would give a four-clique. -/
namespace Erdos151.Order67.Master.H37
open Reduction Exterior41 LowerPrices
open LowerPrices.Pure (zeros)
open private triple zero_pair zero_adj from order67_lean.master.PureTwelve
open private three_of from order67_lean.master.BusyNonusers35
open private anchor from order67_lean.master.PureTwelve
variable {G : Host}

theorem anchorThree (f : Facts G) (p : Spend37.Exterior G) (x : V)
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

end Erdos151.Order67.Master.H37
