import order67_lean.exterior41.Exterior41

/-! An earlier entry to the order-67 exterior transfer.
The room hypothesis follows already at 30 highs, including on the original
host. The four fields of Inputs still have to be provided for that host. -/
namespace Erdos151.Order67.Exterior41
open Reduction

variable {G Q : Host} {rows : Catalogue}

/-- Every vertex meets at most two corners of a fixed triangle. -/
theorem twelve_of_witness (h4 : K4Free G) (w : Witness G Q) : 12 ≤ order Q := by
  have edge : ∃ x y, Q.adj x y := by
    apply Classical.byContradiction
    intro none
    exact w.2.1 ⟨fun _ _ => false, fun _ _ => rfl,
      fun i j _ e => (none ⟨i,j,e⟩).elim⟩
  obtain ⟨x,y,xy⟩ := edge
  obtain ⟨z,_,_,xz,yz,_,_⟩ := w.2.two_triangles xy
  have k : K4Free Q := h4.mono (w.1.trans (marked_sub G))
  have bound : total (fun t => keep (Q.adj x t) 1 + keep (Q.adj y t) 1 +
      keep (Q.adj z t) 1) ≤ total (fun t => keep (support Q t) 2) := by
    apply total_le
    intro t
    by_cases ht : support Q t
    · have no : Q.adj x t → Q.adj y t → Q.adj z t → False :=
        fun a b c => k t x y z (Q.symm a) (Q.symm b) (Q.symm c) ⟨xy,yz,Q.symm xz⟩
      simp only [keep, if_pos ht]
      split <;> split <;> split <;> first
        | omega
        | exact (no (by assumption) (by assumption) (by assumption)).elim
    · have off : ∀ v, ¬ Q.adj v t := fun v e => ht ⟨v,Q.symm e⟩
      simp [keep,ht,off]
  rw [total_add,total_add,indicator,indicator,indicator,total_keep] at bound
  have a := minimum h4 w x ⟨y,xy⟩
  have b := minimum h4 w y ⟨x,Q.symm xy⟩
  have c := minimum h4 w z ⟨x,Q.symm xz⟩
  unfold degree at a b c
  unfold order
  omega

theorem room_of_30 (h4 : K4Free G) (h : 30 ≤ highCount G) : Room G := by
  intro R w
  have := twelve_of_witness h4 w
  omega

theorem order27_of_30 (h4 : K4Free G) (cap : Cap G) (h : 30 ≤ highCount G)
    (data : Inputs G rows) : WitnessCore.OrderFloor G 27 :=
  fun _ w => order27 h4 cap (room_of_30 h4 h) data w

theorem entry30 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : 30 ≤ highCount G) (data : Inputs G rows) : highCount G ≤ 40 :=
  high40 h4 cap bad (room_of_30 h4 h) data

/-- The local work may be restricted to completed hosts. Labelled witness
preservation brings the floor back to the original graph, even if h rose. -/
theorem original_floor30 (h4 : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h : 30 ≤ highCount G)
    (data : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      NoSigning H → Complete H → 30 ≤ highCount H → ∃ book, Inputs H book) :
    WitnessCore.OrderFloor G 27 := by
  obtain ⟨H,k,c,b,_,_,_,mono,_,_,eq,stop,done,_⟩ := reduce67 G h4 cap bad
  have hh := Nat.le_trans h mono
  obtain ⟨_,inputs⟩ := data H k c b stop done hh
  exact fun Q w => order27_of_30 k c hh inputs Q ((eq Q).mpr w)

end Erdos151.Order67.Exterior41
