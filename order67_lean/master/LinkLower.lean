import order67_lean.master.LinkUpper
import order67_lean.master.Spend34

/-! Every edge of a minimal witness has two triangle completions.
At excess twenty there may be one extra marked edge outside the witness.
Its one guaranteed completion suffices by parity of the link degree sum. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices PathRank LowerDensity
open private small_sizes from order67_lean.master.OmitLoss
open scoped Classical
variable {G Q : Host} {v : V}

private theorem witness_gap (f : Facts G) (p : Spend34.Exterior G)
    (hi : exc (J G) ≤ 20) (w : Witness G Q) (v : V) :
    degree (marked G) v ≤ degree Q v + 1 := by
  have lo := f.individual Q w
  have same := f.span (by omega) Q w
  unfold exc at lo hi
  rw [orderJ f.free,p.exactMarks,twice_edges] at hi
  rw [same,twice_edges] at lo
  have sub : Sub (cut Q (Selection32.remaining v)) (cut (marked G) (Selection32.remaining v)) :=
    fun _ _ h => ⟨w.1 h.1,h.2⟩
  have le := twice_mono sub
  rw [twice_edges,twice_edges,Selection32.remove_edges,Selection32.remove_edges] at le
  omega

private theorem incident_link (w : Witness G Q) (v : V) :
    (degree Q v : Int) + degree (marked G) v ≤ 2 * linkEdges (marked G) v := by
  let M := marked G
  have pairs : linkPairs M v = 2 * linkEdges (marked G) v := twice_edges _
  rw [← pairs,link_into]
  change (count (Q.adj v) : Int) + count (M.adj v) ≤ _
  rw [← indicator,← indicator,← total_add]
  apply Exterior41.total_le
  intro u
  by_cases q : Q.adj v u
  · have m : M.adj v u := w.1 q
    obtain ⟨i,j,ne,vi,ui,vj,uj⟩ := w.2.two_triangles q
    have two := count_disjoint_le (U := fun z => M.adj v z ∧ M.adj u z)
      (S := fun z => z = i) (T := fun z => z = j)
      (fun _ h => h.symm ▸ And.intro (w.1 vi) (w.1 ui))
      (fun _ h => h.symm ▸ And.intro (w.1 vj) (w.1 uj))
      (fun _ h g => ne (h.symm.trans g))
    rw [count_singleton,count_singleton] at two
    have : 2 ≤ into M (M.adj v) u := two
    simp only [keep,if_pos q,if_pos m]
    omega
  by_cases m : M.adj v u
  · obtain ⟨z,zv,zu⟩ := m.2
    have vz : M.adj v z := ⟨G.symm zv,u,G.symm m.1,G.symm zu⟩
    have uz : M.adj u z := ⟨G.symm zu,v,m.1,G.symm zv⟩
    have one : count (fun i => i = z) ≤ into M (M.adj v) u :=
      count_mono fun _ e => e.symm ▸ And.intro vz uz
    rw [count_singleton] at one
    simp only [keep,if_neg q,if_pos m]
    omega
  simp [keep,m,q]

private theorem witness_ten (a : Local) (k : K4Free G) (w : Witness G Q) (s : support Q v)
    (small : degree Q v ≤ 9) : 10 ≤ linkEdges (marked G) v := by
  have free := k.mono (w.1.trans (marked_sub G))
  have adm := (a.paths.words _ free w.2).admission path_census free w.2
  obtain ⟨g,hg,m,_,chart,_⟩ := adm v s small
  have ok := List.all_eq_true.mp small_sizes g hg
  unfold omitTest at ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  have lo := ok.1
  rw [chart.ordered_transfer] at lo
  have sub : Sub (cut Q (Q.adj v)) (cut (marked G) ((marked G).adj v)) :=
    fun _ _ t => ⟨w.1 t.1,w.1 t.2.1,w.1 t.2.2⟩
  have count : linkPairs Q v ≤ linkPairs (marked G) v := twice_mono sub
  have pairs : linkPairs (marked G) v = 2 * linkEdges (marked G) v := twice_edges _
  omega

theorem kbounds (a : Local) (f : Facts G) (p : Spend34.Exterior G)
    (hi : exc (J G) ≤ 20) {v : V} (hv : active G v) :
    let h : Int := degree (marked G) v
    let L : Int := linkEdges (marked G) v
    max h 10 ≤ L ∧ L ≤ (h-1)*(h-1)/4 + 1 := by
  have upper := link_upper_active f.free v hv
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul] at upper
  refine ⟨?_,upper⟩
  obtain ⟨Q,w,s⟩ := WitnessCore.active_iff.mp hv
  have gap := witness_gap f p hi w v
  have link := incident_link w v
  by_cases small : degree Q v ≤ 9
  · have := witness_ten a f.free w s small
    omega
  have := degree_mono w.1 v
  omega

end Erdos151.Order67.Master
