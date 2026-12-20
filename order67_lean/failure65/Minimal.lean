import order67_lean.exterior41.Exterior41

/-! Minimise a failed prescription on a spanning subrelation. Only outside
vertices are restored here. Every existing prescribed edge keeps its colour. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

def free (K : Host) (X : Set67) : Set67 := fun v => support K v ∧ ¬ X v
def inside (K : Host) (X : Set67) : Set67 := fun v => support K v ∧ X v
def light (K : Host) (X : Set67) : Set67 := fun v => free K X v ∧ degree K v = 8

structure Critical (K : Host) (X : Set67) : Prop where
  four : K4Free K
  colour : Colourable K
  triangle : NoTriangle K X
  bad : ¬ Blue K X
  minimal : ∀ J, Sub J K → ¬ Sub K J → Blue J X

variable {F K J : Host} {X Y : Set67} {v : V}

/-- Deleted edges impose no colour constraint. The set itself stays fixed. -/
theorem restrict_blue (le : Sub J K) (ok : Blue K X) : Blue J X := by
  obtain ⟨c,g,p⟩ := ok
  exact ⟨c,⟨g.1,fun i j k a b d => g.2 i j k (le a) (le b) (le d)⟩,
    fun i j hi hj e => p i j hi hj (le e)⟩

theorem weaken_blue (le : ∀ v, X v → Y v) (ok : Blue K Y) : Blue K X := by
  obtain ⟨c,g,p⟩ := ok
  exact ⟨c,g,fun i j hi hj e => p i j (le i hi) (le j hj) e⟩

theorem minimise_fixed (four : K4Free F) (ok : Colourable F) (tf : NoTriangle F X)
    (bad : ¬ Blue F X) : ∃ K, Sub K F ∧ Critical K X := by
  obtain ⟨K,⟨le,no⟩,least⟩ := minimise (fun J : Host => pairs J.adj)
    (fun J => Sub J F ∧ ¬ Blue J X) F ⟨fun _ _ e => e,bad⟩
  refine ⟨K,le,four.mono le,ok.mono le,fun i j k a b c t => tf i j k a b c (t.mono le),no,?_⟩
  intro J sub proper
  exact Classical.byContradiction fun h => least J ⟨sub.trans le,h⟩ (sub.proper_iff.mp proper)

/-- Removing prescribed isolates changes neither the constraint nor the
constraint on any future subgraph. -/
theorem trim_iff (le : Sub J K) : Blue J (inside K X) ↔ Blue J X := by
  refine ⟨?_,weaken_blue (fun _ h => h.2)⟩
  rintro ⟨c,g,p⟩
  exact ⟨c,g,fun i j a b e => p i j ⟨⟨j,le e⟩,a⟩ ⟨⟨i,K.symm (le e)⟩,b⟩ e⟩

theorem Critical.trim (m : Critical K X) : Critical K (inside K X) :=
  ⟨m.four,m.colour,fun i j k a b c => m.triangle i j k a.2 b.2 c.2,
    fun h => m.bad ((trim_iff (fun _ _ e => e)).mp h),
    fun J le p => (trim_iff le).mpr (m.minimal J le p)⟩

theorem free_trim (K : Host) (X : Set67) : free K (inside K X) = free K X := by
  funext v
  exact propext ⟨fun h => ⟨h.1,fun a => h.2 ⟨h.1,a⟩⟩, fun h => ⟨h.1,fun t => h.2 t.2⟩⟩

theorem restore_outside (out : ¬ X v) (old : Blue (minus K v) X)
    (s : WitnessCore.Split K (K.adj v)) : Blue K X := by
  obtain ⟨c,g,p⟩ := old
  obtain ⟨f,h,eq⟩ := WitnessCore.restore_vertex (Q := K) (v := v) g s
  refine ⟨f,h,?_⟩
  intro i j a b e
  have keep : (minus K v).adj i j := ⟨e,fun t => out (t ▸ a),fun t => out (t ▸ b)⟩
  exact (eq i j keep).trans (p i j a b keep)

theorem Critical.strong (m : Critical K X) (hv : free K X v) :
    ¬ WitnessCore.Split K (K.adj v) := by
  obtain ⟨y,e⟩ := hv.1
  have ok := m.minimal (minus K v) (cut_sub ..) (fun rev => (rev e).2.1 rfl)
  exact fun s => m.bad (restore_outside hv.2 ok s)

theorem Critical.eight (m : Critical K X) (hv : free K X v) : 8 ≤ degree K v := by
  by_cases small : count (K.adj v) ≤ 7
  · exact (m.strong hv (WitnessCore.split_of_le_seven (m.four v) small)).elim
  · unfold degree
    omega

/-- The endpoint off X protects the prescription when the edge is put back. -/
theorem Critical.two (m : Critical K X) {u : V} (hv : ¬ X v) (e : K.adj v u) :
    ∃ a b, a ≠ b ∧ K.adj v a ∧ K.adj u a ∧ K.adj v b ∧ K.adj u b := by
  obtain ⟨c,g,p⟩ := m.minimal (withoutEdge K v u) (fun _ _ t => t.1)
    (fun rev => (rev e).2 (.inl ⟨rfl,rfl⟩))
  apply Classical.byContradiction
  intro no
  obtain ⟨f,h,eq⟩ := g.restore_edge (fun a b va ua vb ub =>
    Classical.byContradiction fun ne => no ⟨a,b,ne,va,ua,vb,ub⟩)
  apply m.bad
  refine ⟨f,h,?_⟩
  intro i j a b ij
  have t : (withoutEdge K v u).adj i j :=
    ⟨ij,fun k => k.elim (fun z => hv (z.1 ▸ a)) (fun z => hv (z.2 ▸ b))⟩
  exact (eq i j t).trans (p i j a b t)

end Erdos151.Order67.Failure
