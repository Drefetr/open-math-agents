import order67_lean.master.SmallCensus
import order67_lean.pathrank.Numbering

/-! The path and density tables use the same 68 ordered adjacency matrices.
Compare every path group on a matching matrix to the density clauses. A hit
is certified by a specific position in the link, so no truncation assumptions
on the masks are required. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerDensity PathRank

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem listed_rows :
    Small.cases89.all (fun c => book.any (fun g => g.rows == c.rows)) = true := by
  decide +kernel

private theorem small_listed (c : Small.Case) (hc : c ∈ Small.cases89) :
    Listed c.rows := by
  obtain ⟨g,hg,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp listed_rows c hc)
  exact ⟨g,hg,eq_of_beq e⟩

/-- The path census and the density census use the same relabelling. -/
theorem path_census : PathRank.Census := by
  intro n lo hi L sh
  obtain ⟨c,hc,⟨r⟩⟩ := small_census n lo hi L
    ⟨sh.triangle,sh.minimum,sh.maximum,sh.cut⟩
  exact ⟨c.rows,small_listed c hc,⟨⟨r.idx,r.inj,r.onto,r.adj⟩⟩⟩

private def covers (c : Small.Case) (g : PathRank.Group) : Bool :=
  if g.rows == c.rows then
    g.masks.all fun m => c.clauses.all fun s =>
      (List.finRange c.rows.length).any fun i => s.testBit i.val && m.testBit i.val
  else true

private theorem all_covers : Small.cases89.all (fun c => book.all (covers c)) = true := by
  decide +kernel

/-- The very same numbered link and degree mask used by the path test
satisfy all the small-link exclusions, including those forced by degree. -/
theorem small_screen {Q : Host} (w : WordTest Q) : Small.Screens Q := by
  intro v hv hi c hc a s hs _
  let b : PathRank.Frame Q v c.rows := ⟨a.f,a.inj,a.adj,a.onto,a.row⟩
  obtain ⟨p,m,hg,hm,_⟩ := w v hv hi c.rows (small_listed c hc) b
  have good := List.all_eq_true.mp (List.all_eq_true.mp all_covers c hc) _ hg
  simp only [covers,beq_self_eq_true,if_true] at good
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp good _ hm) s hs)
  rw [Bool.and_eq_true] at h
  obtain ⟨si,mi⟩ := h
  exact ⟨i,si,((b.chart (fun _ => False) p m).heavy i).mp mi⟩

end Erdos151.Order67.Master
