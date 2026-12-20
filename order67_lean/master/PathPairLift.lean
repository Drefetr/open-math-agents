import order67_lean.master.PathPairLabels
import order67_lean.master.PathPairs
import order67_lean.master.PathRules

namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41 PathRank
open scoped Classical
variable {H : Host} {w x y z : V} {d : Nat}

private theorem invoke (k : K4Free H) (a : Numbered H (residual H w) x z)
    (bound : d ≤ 5) (row : PairProfile a.graph d) (inside : Bool)
    (edge : inside = true → a.graph.adj 0 2 ∧ a.graph.adj 1 2) :
    ∃ p, request inside p = true ∧ Valid a.graph p := by
  have four : K4Free a.graph := fun _ _ _ _ a b c tr => k _ _ _ _ a.2.2 b.2.2 c.2.2
    ⟨tr.1.2.2,tr.2.1.2.2,tr.2.2.2.2⟩
  obtain ⟨u,sm,e⟩ := encodePair row
  have g := fun h => (edge h).2
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  cases inside
  · rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkedPair e four sm g dual00
    · exact checkedPair e four sm g dual01
    · exact checkedPair e four sm g dual02
    · exact checkedPair e four sm g dual03
    · exact checkedPair e four sm g dual04
    · exact checkedPair e four sm g dual05
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (show ¬ (2 : I).val ≤ 0+1 by decide) ((row 2 (by decide)).mp (edge rfl).1).2 |>.elim
  · exact checkedPair e four sm g dual11
  · exact checkedPair e four sm g dual12
  · exact checkedPair e four sm g dual13
  · exact checkedPair e four sm g dual14
  · exact checkedPair e four sm g dual15

private theorem nil_at {p : Nat} {a : Numbered H (residual H w) x z} {i : I}
    (e : head p i = i) (m : a.s i) (u : V) : ¬ arc a p (a.f i) u := by
  rintro ⟨j,k,q,h,r,_⟩
  obtain rfl := a.inj j i q.1 m r
  exact a.graph.loopless _ (h ▸ e ▸ q)

theorem two_out (k : K4Free H) (small : count (residual H w) ≤ 7)
    (rx : residual H w x) (rz : residual H w z) (xz : ¬ H.adj x z) (ne : x ≠ z)
    (wy : H.adj w y) : RowPlacement H w x y z := by
  obtain ⟨a,d,b,row,_⟩ := pairLabels small rx rz rx ne xz (fun h => (h rfl).elim)
  obtain ⟨p,r,g⟩ := invoke k a b row false (fun h => nomatch h)
  simp only [request,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at r
  have n := nil_at (a := a) r.1 a.start.1
  have m := nil_at (a := a) r.2 (a.dest ne.symm).1
  rw [a.start.2] at n
  rw [(a.dest ne.symm).2] at m
  exact (rules a g).placement k (by simp [stitch,rx.2.2,rz.2.2,wy,headCross,n,m])

theorem all_out (k : K4Free H) (small : count (residual H w) ≤ 7)
    (rx : residual H w x) (ry : residual H w y) (rz : residual H w z)
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z) :
    RowPlacement H w x y z := by
  obtain ⟨a,d,b,row,mid⟩ := pairLabels small rx rz ry ne xz (fun _ => xy)
  obtain ⟨active,ay⟩ := mid (fun e => H.loopless _ (e ▸ xy))
  obtain ⟨s0,ax⟩ := a.start
  obtain ⟨s1,az⟩ := a.dest ne.symm
  have h0 : a.graph.adj 0 2 := ⟨s0,active,by rw [ax,ay]; exact xy⟩
  have h1 : a.graph.adj 1 2 := ⟨s1,active,by rw [az,ay]; exact H.symm yz⟩
  obtain ⟨p,r,g⟩ := invoke k a b row true (fun _ => ⟨h0,h1⟩)
  have q : picked p 0 2 = picked p 1 2 := by simpa [request] using r
  apply (rules a g).placement k
  simp only [stitch,rx.2.2,ry.2.2,rz.2.2,if_false]
  have rel : headColour (arc a p) (a.f 0) (a.f 2) = headColour (arc a p) (a.f 2) (a.f 1) := by
    rw [colour a p h0,(rules a g).inner.1 (a.f 2) (a.f 1),colour a p h1,q]
  simpa only [ax,ay,az] using rel

end Erdos151.Order67.Master.Heads
